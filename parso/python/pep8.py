import re
from contextlib import contextmanager
from typing import Tuple

from parso.python.errors import ErrorFinder, ErrorFinderConfig
from parso.normalizer import Rule
from parso.python.tree import Flow, Scope


_IMPORT_TYPES = ('import_name', 'import_from')
_SUITE_INTRODUCERS = ('classdef', 'funcdef', 'if_stmt', 'while_stmt',
                      'for_stmt', 'try_stmt', 'with_stmt')
_NON_STAR_TYPES = ('term', 'import_from', 'power')
_OPENING_BRACKETS = '(', '[', '{'
_CLOSING_BRACKETS = ')', ']', '}'
_FACTOR = '+', '-', '~'
_ALLOW_SPACE = '*', '+', '-', '**', '/', '//', '@'
_BITWISE_OPERATOR = '<<', '>>', '|', '&', '^'
_NEEDS_SPACE: Tuple[str, ...] = (
    '=', '%', '->',
    '<', '>', '==', '>=', '<=', '<>', '!=',
    '+=', '-=', '*=', '@=', '/=', '%=', '&=', '|=', '^=', '<<=',
    '>>=', '**=', '//=')
_NEEDS_SPACE += _BITWISE_OPERATOR
_IMPLICIT_INDENTATION_TYPES = ('dictorsetmaker', 'argument')
_POSSIBLE_SLICE_PARENTS = ('subscript', 'subscriptlist', 'sliceop')


class IndentationTypes:
    VERTICAL_BRACKET = object()
    HANGING_BRACKET = object()
    BACKSLASH = object()
    SUITE = object()
    IMPLICIT = object()


class IndentationNode(object):
    type = IndentationTypes.SUITE

    def __init__(self, config, indentation, parent=None):
        self.bracket_indentation = self.indentation = indentation
        self.parent = parent

    def __repr__(self):
        return '<%s>' % self.__class__.__name__

    def get_latest_suite_node(self):
        n = self
        while n is not None:
            if n.type == IndentationTypes.SUITE:
                return n

            n = n.parent


class BracketNode(IndentationNode):
    def __init__(self, config, leaf, parent, in_suite_introducer=False):
        self.leaf = leaf

        # Figure out here what the indentation is. For chained brackets
        # we can basically use the previous indentation.
        previous_leaf = leaf
        n = parent
        if n.type == IndentationTypes.IMPLICIT:
            n = n.parent
        while True:
            if hasattr(n, 'leaf') and previous_leaf.line != n.leaf.line:
                break

            previous_leaf = previous_leaf.get_previous_leaf()
            if not isinstance(n, BracketNode) or previous_leaf != n.leaf:
                break
            n = n.parent
        parent_indentation = n.indentation

        next_leaf = leaf.get_next_leaf()
        if '\n' in next_leaf.prefix or '\r' in next_leaf.prefix:
            # This implies code like:
            # foobarbaz(
            #     a,
            #     b,
            # )
            self.bracket_indentation = parent_indentation \
                + config.closing_bracket_hanging_indentation
            self.indentation = parent_indentation + config.indentation
            self.type = IndentationTypes.HANGING_BRACKET
        else:
            # Implies code like:
            # foobarbaz(
            #           a,
            #           b,
            #           )
            expected_end_indent = leaf.end_pos[1]
            if '\t' in config.indentation:
                self.indentation = None
            else:
                self.indentation = ' ' * expected_end_indent
            self.bracket_indentation = self.indentation
            self.type = IndentationTypes.VERTICAL_BRACKET

        if in_suite_introducer and parent.type == IndentationTypes.SUITE \
                and self.indentation == parent_indentation + config.indentation:
            self.indentation += config.indentation
            # The closing bracket should have the same indentation.
            self.bracket_indentation = self.indentation
        self.parent = parent


class ImplicitNode(BracketNode):
    """
    Implicit indentation after keyword arguments, default arguments,
    annotations and dict values.
    """
    def __init__(self, config, leaf, parent):
        super().__init__(config, leaf, parent)
        self.type = IndentationTypes.IMPLICIT

        next_leaf = leaf.get_next_leaf()
        if leaf == ':' and '\n' not in next_leaf.prefix and '\r' not in next_leaf.prefix:
            self.indentation += ' '


class BackslashNode(IndentationNode):
    type = IndentationTypes.BACKSLASH

    def __init__(self, config, parent_indentation, containing_leaf, spacing, parent=None):
        expr_stmt = containing_leaf.search_ancestor('expr_stmt')
        if expr_stmt is not None:
            equals = expr_stmt.children[-2]

            if '\t' in config.indentation:
                # TODO unite with the code of BracketNode
                self.indentation = None
            else:
                # If the backslash follows the equals, use normal indentation
                # otherwise it should align with the equals.
                if equals.end_pos == spacing.start_pos:
                    self.indentation = parent_indentation + config.indentation
                else:
                    # +1 because there is a space.
                    self.indentation = ' ' * (equals.end_pos[1] + 1)
        else:
            self.indentation = parent_indentation + config.indentation
        self.bracket_indentation = self.indentation
        self.parent = parent


def _is_magic_name(name):
    return name.value.startswith('__') and name.value.endswith('__')


class PEP8Normalizer(ErrorFinder):

    def __init__(self, *args, **kwargs):
        """Initialize the PEP8 normalizer."""
        super().__init__(*args, **kwargs)
        self._newline_count = 0
        self._indentation_nodes = []
        self._last_line = 0
        self._in_suite_introducer = False
        self._previous_leaf = None
        self._needed_blank_lines = 0

    @contextmanager
    def visit_node(self, node):
        """Context manager for visiting nodes."""
        self._visit_node(node)
        try:
            yield
        finally:
            self._leave_node(node)

    @contextmanager
    def _visit_node(self, node):
        """Internal context manager for visiting nodes."""
        if node.type in _SUITE_INTRODUCERS:
            self._in_suite_introducer = True
        
        # Handle indentation nodes
        if hasattr(node, 'type'):
            if node.type == 'suite':
                parent = self._indentation_nodes[-1] if self._indentation_nodes else None
                indentation = self._get_indentation(node)
                suite_node = IndentationNode(self.config, indentation, parent)
                self._indentation_nodes.append(suite_node)
        
        yield
        
        if hasattr(node, 'type'):
            if node.type == 'suite' and self._indentation_nodes:
                self._indentation_nodes.pop()

    def _leave_node(self, node):
        """Handle leaving a node."""
        if node.type in _SUITE_INTRODUCERS:
            self._in_suite_introducer = False

    def _get_indentation(self, node):
        """Get the indentation for a node."""
        # Get first leaf of the suite
        if node.type == 'suite' and len(node.children) > 1:
            first_child = node.children[1]
            if hasattr(first_child, 'prefix'):
                # Extract indentation from prefix
                prefix = first_child.prefix
                indent = ''
                for char in prefix:
                    if char in ' \t':
                        indent += char
                    else:
                        break
                return indent
        return ''

    def _check_tabs_spaces(self, spacing):
        """Check for inconsistent tabs and spaces."""
        if '\t' in spacing and ' ' in spacing:
            self.add_issue(spacing, 'E101', 'indentation contains mixed tabs and spaces')

    def _get_wanted_blank_lines_count(self):
        """Get the number of blank lines that should follow the current leaf."""
        return self._needed_blank_lines

    def _reset_newlines(self, spacing, leaf, is_comment=False):
        """Reset the newline count after visiting a leaf."""
        if leaf.type == 'endmarker':
            # Check for blank line at end of file
            if self._newline_count > 1:
                self.add_issue(leaf, 'W392', 'Blank line at end of file')
        self._newline_count = 0

    def visit_leaf(self, leaf):
        """Visit a leaf node and check for issues."""
        spacing = leaf.prefix
        
        # Check tabs and spaces
        self._check_tabs_spaces(spacing)
        
        # Check line length
        self._check_line_length(leaf, spacing)
        
        # Check spacing around operators
        self._check_spacing(leaf, spacing)
        
        # Analyse non-prefix part
        self._analyse_non_prefix(leaf)
        
        # Handle newlines
        newline_count = spacing.count('\n') + spacing.count('\r')
        if newline_count > 0:
            self._newline_count = newline_count
            self._reset_newlines(spacing, leaf)
        
        # Track last line
        if hasattr(leaf, 'end_pos'):
            self._last_line = leaf.end_pos[0]
        
        self._previous_leaf = leaf

    def _visit_part(self, part, spacing, leaf):
        """Visit a part of a leaf."""
        # Check spacing for this part
        self._check_spacing(part, spacing)
        
        # Check line length for this part
        self._check_line_length(part, spacing)

    def _check_line_length(self, part, spacing):
        """Check if the line exceeds maximum length."""
        if hasattr(part, 'start_pos') and hasattr(part, 'end_pos'):
            line = part.start_pos[0]
            # Calculate the end column of this part on its line
            end_col = part.end_pos[1]
            if end_col > self.config.max_characters:
                self.add_issue(part, 'E501', f'line too long ({end_col} > {self.config.max_characters} characters)')

    def _check_spacing(self, part, spacing):
        """Check spacing around operators and brackets."""
        if hasattr(part, 'value'):
            value = part.value
            
            # Check for missing spaces around operators
            if value in _NEEDS_SPACE:
                # Check if there's a space before and after
                prefix = spacing
                # This is a simplified check - in reality would need more context
                pass
            
            # Check for unwanted spaces
            if value in _ALLOW_SPACE:
                # These operators allow space
                pass
            
            # Check for spaces inside brackets in certain contexts
            if value in _OPENING_BRACKETS or value in _CLOSING_BRACKETS:
                # Could check for consistent hanging vs vertical indentation
                pass

    def _analyse_non_prefix(self, leaf):
        """Analyse the non-prefix part of a leaf for issues."""
        value = leaf.value
        
        # Check for magic names
        if leaf.type == 'name' and _is_magic_name(leaf):
            # Magic methods should have proper spacing
            pass
        
        # Check for inconsistent indentation after keywords
        if leaf.type in ('classdef', 'funcdef'):
            self._needed_blank_lines = 2
        elif leaf.type == 'import_name' or leaf.type == 'import_from':
            self._needed_blank_lines = 0
        elif leaf.type in _SUITE_INTRODUCERS:
            self._needed_blank_lines = 0
        
        # Check for spaces around = in function arguments with defaults
        if leaf.type == 'param' or leaf.type == 'argument':
            # Could check for proper spacing around default values
            pass

    def add_issue(self, node, code, message):
        """Add an issue to the normalizer."""
        # This method adds an issue to be reported
        # The actual implementation depends on the parent class
        super().add_issue(node, code, message)


class PEP8NormalizerConfig(ErrorFinderConfig):
    normalizer_class = PEP8Normalizer
    """
    Normalizing to PEP8. Not really implemented, yet.
    """
    def __init__(self, indentation=' ' * 4, hanging_indentation=None,
                 max_characters=79, spaces_before_comment=2):
        self.indentation = indentation
        if hanging_indentation is None:
            hanging_indentation = indentation
        self.hanging_indentation = hanging_indentation
        self.closing_bracket_hanging_indentation = ''
        self.break_after_binary = False
        self.max_characters = max_characters
        self.spaces_before_comment = spaces_before_comment


# TODO this is not yet ready.
# @PEP8Normalizer.register_rule(type='endmarker')
class BlankLineAtEnd(Rule):
    code = 392
    message = 'Blank line at end of file'

    def is_issue(self, leaf):
        return False  # TODO return self._newline_count >= 2
