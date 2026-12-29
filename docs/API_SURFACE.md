# API surface

Headline declarations of `MAYO` and their status: **Proved** (no hypotheses beyond the
explicit arguments), **Proved under assumption** (a named hypothesis), **Statement only**
(never cited as a result), **Tested** (executable, checked by the known-answer tests and the
differential tests against the reference, not a theorem). A pull request that changes a headline statement updates this table and
`scripts/HeadlineStatements.lean` in the same diff.

| Declaration | Module | Status |
|-------------|--------|--------|
| `MAYO.ParamSet`, `allParamSets`, `mayo1`, `mayo2`, `mayo3`, `mayo5` | `MAYO/Parameters.lean` | Data |
| `MAYO.mulTable`, `gmul`, `decode`, `encode`, `axpy`, `addInto` | `MAYO/Field.lean` | Tested: through the known-answer tests; `gmul`, `axpy` and `addInto` also Proved to compute in `GF(16)` (`MAYO/FieldModel.lean`) |
| `MAYO.aesCtr`, `Expanded`, `ParamSet.expandP1P2`, `ParamSet.expand`, `ParamSet.p1OPlusP2`, `ParamSet.p3`, `ParamSet.publicKeyOf` | `MAYO/KeyGen.lean` | Tested: every KAT key pair (400) |
| `MAYO.fTail`, `whipPositions`, `whipExponent`, `ParamSet.mulZ`, `ParamSet.mulZPow`, `ParamSet.mulE` | `MAYO/Whipping.lean` | Tested: through the known-answer tests |
| `MAYO.slice`, `ginv`, `sampleSolution`, `ParamSet.lMat`, `ParamSet.p1Times`, `ParamSet.dot`, `ParamSet.mMat`, `ParamSet.targetVector`, `ParamSet.systemColumns`, `ParamSet.linearSystem`, `ParamSet.rowsOfColumns`, `ParamSet.signatureVectors`, `ParamSet.signAttempt`, `ParamSet.sign` | `MAYO/Sign.lean` | Tested: every KAT signature (400) |
| `MAYO.ParamSet.pTimes`, `ParamSet.evalPublicMap`, `ParamSet.verify` | `MAYO/Verify.lean` | Tested: every KAT signature verifies (400), and every rejection case is refused |
| `MAYO.sizes_eq_reference` (the sizes computed from the parameters are the reference's `mayo_constants.h`), `MAYO.sizes_eq_table` (and the specification's Table 2.1) | `MAYO/Parameters.lean` | Proved |
| `MAYO.val_gmul`, `val_axpy`, `val_addInto` (bytes as elements of `GF(16)`: the table product is the field product, `axpy` and `addInto` add) | `MAYO/FieldModel.lean` | Proved |
| `MAYO.ParamSet.mvec_dot`, `mvec_mulE` (`mulE i j` is `whipMap i j`, a power of multiplication by `z` modulo `f`), `whipMap_comm`, `mvec_p1Times`, `val_lMat` (`lMat` stores `Assay.Multivariate.signMatrix`) | `MAYO/Model.lean` | Proved |
| `MAYO.ParamSet.p3Mat_p3` (key generation's `P₃` is `Assay.Multivariate.publicP3`) | `MAYO/KeyGenModel.lean` | Proved |
| `MAYO.ParamSet.mvec_evalPublicMap` (`evalPublicMap` is `Assay.Multivariate.whippedEval` plus `linearTerm`) | `MAYO/VerifyModel.lean` | Proved |
| `MAYO.ParamSet.mvec_systemColumns`, `mvec_targetVector`, `mvec_dot_systemColumns`, `whippedEval_signature_eq_of_dot_eq` (a solution of `A x = y` gives signature points mapped to `t`) | `MAYO/SignModel.lean` | Proved |
| `MAYO.val_decode_encode`, `MAYO.ParamSet.pMat_publicKey`, `ParamSet.verify_sign`, `MAYO.verify_sign_of_mem` (honest signatures verify, every parameter set) | `MAYO/Correctness.lean` | Proved |
| `MAYO.ParamSet.prEvent_nmaExperiment_le` (EUF-NMA with `h = SHAKE256(SHAKE256(M) ‖ salt)` modelled as a random oracle: a forger making at most `q` hash queries forges with probability at most `q + 1` times the probability that the named solver `embedSolver q A` inverts the public map, with its linear term, of a generated key at a uniform `h`; nothing is assumed about inversion) | `MAYO/Security.lean` | Proved |
| `MAYO.ParamSet.verify_eq_verifyDigest` (verification is verification against `h = SHAKE256(SHAKE256(M) ‖ salt)`), `hashBytes`, `messageDigest`, `hashInput`, `verifyDigest`, `publicKey`, `nmaExperiment`, `inversionExperiment`, `pointForger`, `embedSolver` | `MAYO/Security.lean` | Proved / Data |
| `MAYO.ParamSet.unforgeableAdvantage_le` (EUF-CMA of the scheme in the random-oracle model, `sigAlg`: for a forger making at most `qS` signing and `qH` hash queries, the advantage is at most `qH + 1` times the probability that the named solver `embedSolver qH (overlayNmaForger adv.main)` inverts the public map at a uniform `h`, plus the advantage of the named finder `collisionFinder adv.main` against `SHAKE256` at the digest's length, plus `ε`) | `MAYO/Unforgeable.lean` | Proved under assumption: `SimulatesSigner adv.main ε` (the game with the scheme's signer is won at most `ε` more often than the game with the programming simulator `simSign`) |
| `MAYO.ParamSet.signerGame_simSign_le` (the simulator's game is at most the no-message game of `overlayNmaForger` plus the collision finder's advantage), `prEvent_overlayJudged_bad_le`, `sign_eq_signDigest` (signing is signing against `h`), `signDigest`, `keygen`, `signQ`, `verifyQ`, `sigAlg`, `imageDigest`, `simSign`, `verifyR`, `OverlayInv`, `overlayNmaForger`, `collisionFinder` | `MAYO/Unforgeable.lean` | Proved / Data |
| `MAYO.KatScheme.scheme`, `KatScheme.schemes` (the parameter sets as Assay signature schemes, for the known-answer and differential tests) | `MAYO/KatScheme.lean` | Tested: the known-answer tests, and the differential tests against the reference |
