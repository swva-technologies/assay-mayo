# API surface

Headline declarations of `MAYO` and their status: **Proved** (no hypotheses beyond the
explicit arguments), **Proved under assumption** (a named hypothesis), **Statement only**
(never cited as a result), **Tested** (executable, checked by the known-answer tests, not a
theorem). A pull request that changes a headline statement updates this table and
`scripts/HeadlineStatements.lean` in the same diff.

| Declaration | Module | Status |
|-------------|--------|--------|
| `MAYO.ParamSet`, `allParamSets`, `mayo1`, `mayo2`, `mayo3`, `mayo5` | `MAYO/Parameters.lean` | Data |
| `MAYO.mulTable`, `gmul`, `decode`, `encode`, `axpy`, `addInto` | `MAYO/Field.lean` | Tested: through the known-answer tests |
| `MAYO.aesCtr`, `Expanded`, `ParamSet.expandP1P2`, `ParamSet.expand`, `ParamSet.p1OPlusP2`, `ParamSet.p3`, `ParamSet.publicKeyOf` | `MAYO/KeyGen.lean` | Tested: every KAT key pair (400) |
| `MAYO.fTail`, `whipPositions`, `whipExponent`, `ParamSet.mulZPow`, `ParamSet.mulE` | `MAYO/Whipping.lean` | Tested: through the known-answer tests |
| `MAYO.slice`, `xorCounterBlock`, `lambdaStream`, `ginv`, `sampleSolution`, `ParamSet.lMat`, `ParamSet.p1Times`, `ParamSet.dot`, `ParamSet.linearSystem`, `ParamSet.rowsOfColumns`, `ParamSet.sign` | `MAYO/Sign.lean` | Tested: every KAT signature (400) |
| `MAYO.ParamSet.pTimes`, `ParamSet.evalPublicMap`, `ParamSet.verify` | `MAYO/Verify.lean` | Tested: every KAT signature verifies (400), and every rejection case is refused |
| `MAYO.sizes_eq_reference` (the sizes computed from the parameters are the reference's `mayo_constants.h`), `MAYO.sizes_eq_table` (and the specification's Table 2.1) | `MAYO/Parameters.lean` | Proved |
