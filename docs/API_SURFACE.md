# API surface

Headline declarations of `MAYO` and their status: **Proved** (no hypotheses beyond the
explicit arguments), **Proved under assumption** (a named hypothesis), **Statement only**
(never cited as a result), **Tested** (executable, checked by the known-answer tests, not a
theorem). A pull request that changes a headline statement updates this table and
`scripts/HeadlineStatements.lean` in the same diff.

| Declaration | Module | Status |
|-------------|--------|--------|
| `MAYO.ParamSet`, `allParamSets`, `mayo1`, `mayo2`, `mayo3`, `mayo5` | `MAYO/Parameters.lean` | Data |
| `MAYO.sizes_eq_reference` (the sizes computed from the parameters are the reference's `mayo_constants.h`), `MAYO.sizes_eq_table` (and the specification's Table 2.1) | `MAYO/Parameters.lean` | Proved |
