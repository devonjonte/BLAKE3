#!/usr/bin/env python3
"""Controls for the contracts and declarations checked against rustdoc."""
import unittest

import api
from api import check_page, check_traits, check_walk


class Contracts(unittest.TestCase):
    docs = '# Trait implementations\n\n- `Clone` copies the bytes.\n'
    walk = '// WALKED\n// Thing::new Thing::Clone\n// NOT_WALKED\n// Thing::Drop: A live token must be consumed.\n// END\n'
    ops = {'Thing::new', 'Thing::Clone', 'Thing::Drop'}

    def test_exact_inventory_passes(self):
        check_traits('Thing', {'Clone'}, self.docs)
        check_walk('walk', self.ops, self.walk)

    def test_new_trait_needs_a_contract_in_its_section(self):
        with self.assertRaisesRegex(ValueError, 'missing.*Debug'):
            check_traits('Thing', {'Clone', 'Debug'}, self.docs + '# Elsewhere\n- `Debug` prints it.\n')

    def test_a_contract_may_run_over_lines(self):
        check_traits('Thing', {'Clone', 'Debug'}, '# Trait implementations\n\n- `Clone` copies\n  the bytes.\n- `Debug` prints them.\n\nMore words.\n')
        with self.assertRaisesRegex(ValueError, 'malformed'):
            check_traits('Thing', {'Clone'}, '# Trait implementations\n\n- `Clone` copies the bytes\n')

    def test_a_type_with_no_trait_needs_no_section(self):
        check_traits('Thing', set(), 'A thing.\n')
        with self.assertRaisesRegex(ValueError, 'expected one'):
            check_traits('Thing', {'Clone'}, 'A thing.\n')

    def test_removed_trait_leaves_a_stale_contract(self):
        with self.assertRaisesRegex(ValueError, 'stale.*Clone'):
            check_traits('Thing', set(), self.docs)

    def test_new_operation_needs_a_walk_or_reason(self):
        with self.assertRaisesRegex(ValueError, 'missing.*Thing::reset'):
            check_walk('walk', self.ops | {'Thing::reset'}, self.walk)

    def test_removed_operation_leaves_a_stale_declaration(self):
        with self.assertRaisesRegex(ValueError, 'stale.*Thing::new'):
            check_walk('walk', self.ops - {'Thing::new'}, self.walk)

    def test_an_omission_needs_a_reason(self):
        with self.assertRaisesRegex(ValueError, 'reason'):
            check_walk('walk', self.ops, self.walk.replace(': A live token must be consumed.', ''))

    def test_hidden_impl_not_required_in_trait_contracts(self):
        doc = {
            "0": {"id": 0, "name": "Demo", "visibility": "public", "attrs": [],
                  "docs": "Demo.\n\n# Trait implementations\n\n- `Clone` copies Demo.",
                  "inner": {"struct": {"generics": {"params": []}, "impls": [1, 2]}}},
            "1": {"id": 1, "name": None, "visibility": "default", "attrs": [],
                  "inner": {"impl": {"trait": {"path": "Clone"}, "for": {"resolved_path": {"id": 0}}, "items": [], "generics": {"params": []}}}},
            "2": {"id": 2, "name": None, "visibility": "default", "attrs": ["#[doc(hidden)]"],
                  "inner": {"impl": {"trait": {"path": "PreparedSealed"}, "for": {"resolved_path": {"id": 0}}, "items": [], "generics": {"params": []}}}},
        }
        old = (getattr(api, "ix", None), getattr(api, "checking", False), list(api.out), set(api.seen), getattr(api, "covered", set()), getattr(api, "operations", set()))
        try:
            api.ix, api.checking, api.out, api.seen, api.covered, api.operations = doc, True, [], set(), set(), set()
            api.show_type(doc["0"], "demo::Demo")
            rendered = "\n".join(api.out)
            self.assertIn("Implements: `Clone`.", rendered)
            self.assertNotIn("PreparedSealed", rendered)
        finally:
            api.ix, api.checking, api.out, api.seen, api.covered, api.operations = old

    def test_check_page_rejects_duplicated_api_preamble_and_drift(self):
        listed = "```rust\nconst OUT_LEN: usize\n```\n"
        good = "# Overview\n\n## Using the API\n\nShort intro.\n\n## Crate root\n\n" + listed
        check_page("docs/core-api.md", good, listed)

        with self.assertRaisesRegex(ValueError, "stale duplicated API listing"):
            check_page("docs/core-api.md", "### `struct Hash`\n\n## Crate root\n\n" + listed, listed)
        with self.assertRaisesRegex(ValueError, "stale duplicated API listing"):
            check_page("docs/core-api.md", "```rust\nconst OUT_LEN: usize\n```\n\n## Crate root\n\n" + listed, listed)
        with self.assertRaisesRegex(ValueError, "expected one"):
            check_page("docs/core-api.md", "# Overview\n\n### Crate root\n\n" + listed, listed)
        with self.assertRaisesRegex(ValueError, "expected one"):
            check_page("docs/core-api.md", good + "\n## Crate root\n\n" + listed, listed)
        with self.assertRaisesRegex(ValueError, "expected one"):
            check_page("docs/core-api.md", "## Crate root\nProse without blank line.\n\n## Crate root\n\n" + listed, listed)
        with self.assertRaisesRegex(ValueError, "expected a blank line"):
            check_page("docs/core-api.md", "# Overview\n\n## Crate root\n" + listed, listed)
        with self.assertRaisesRegex(ValueError, "differs from the crate's"):
            check_page("docs/core-api.md", good + "extra\n", listed)


if __name__ == '__main__':
    unittest.main()
