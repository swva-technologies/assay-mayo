# assay-mayo

A Lean 4 model of the MAYO signature scheme (NIST round 3) on
[Assay](https://github.com/swva-technologies/assay): the reference specification as
executable Lean, checked byte for byte against the official known-answer tests, with
theorems on the same definitions.

**Target.** NIST's round-3 package `MAYO.zip`, its reference implementation, KATs and
specification, pinned by SHA-256: recorded in [`docs/PLAN.md`](docs/PLAN.md).

## Status

| Item | Status |
|------|--------|
| Parameter sets | the four round-3 sets; sizes proved equal to the reference's constants and the specification's table |
| Key generation, signing, verification | executable; every KAT key pair and signature reproduced |
| Known-answer tests | all 400: key pairs and signatures match, every signature verifies, rejection cases refused |
| Correctness | proved: honest signatures verify, every parameter set (`MAYO.verify_sign_of_mem`) |
| Differential tests | keys, signed messages and verdicts agree with the reference built under ASan and UBSan, on random and modified inputs (`lake exe diff`) |
| Security theorems | EUF-NMA proved in the random-oracle model, reduced to inverting the public map (`prEvent_nmaExperiment_le`); EUF-CMA proved under the named simulator assumption `SimulatesSigner`: at most `qH + 1` times inversion, plus a named collision finder's advantage against `SHAKE256`, plus the assumption's `ε` (`unforgeableAdvantage_le`) |

Each theorem's status (Proved, Proved under assumption, Statement only, Tested) is in
[`docs/API_SURFACE.md`](docs/API_SURFACE.md); cite results only with it.

## Building

```bash
./scripts/setup_lean_env.sh     # elan and the Lean toolchain, SHA-256 verified
source ~/.elan/env
lake exe cache get              # Mathlib build cache
lake build                      # the MAYO library
./scripts/fetch_kat.sh          # the reference's KATs into kat/reference/ (data only)
lake exe kat                    # known-answer tests (KAT_KEYGEN_TESTS, KAT_SIGN_TESTS,
                                #   KAT_VERIFY_TESTS, KAT_REJECT_TESTS, KAT_FIRST,
                                #   KAT_FILES=MAYO_1,...)
./scripts/build_reference.sh    # the reference, under ASan and UBSan, into .lake/reference/
lake exe diff                   # differential tests against it (DIFF_CASES, DIFF_FILES, ...)
```

CI runs Assay's shared gates (`assay-gates.yml`) at the Assay commit pinned in
`lakefile.lean`: the build without warnings, no `sorry`, no `axiom` declarations, manifest
drift, hypothesis consumption, the axiom audit, the headline statement freeze, the naming
rule, the known-answer tests and the differential tests against the reference.
