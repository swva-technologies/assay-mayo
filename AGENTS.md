# AGENTS.md — assay-mayo project guidance

> This file and `AGENTS.md` must remain byte-identical below this header. When
> updating one, update both in the same commit.

## What this project is

assay-mayo is a Lean 4 model of the MAYO signature scheme (NIST round 3) on the Assay
framework (github.com/swva-technologies/assay) and VCVio: an executable model that reproduces
the official known-answer tests byte for byte, and proofs about the construction. The target
(NIST's round-3 package, its KATs, the specification) is in `docs/PLAN.md`.

The Lean library and namespace are `MAYO`. Never declare anything in a top-level
`Torsor` namespace (Mathlib has `class Torsor`); Assay's namespace is `Assay`.

For state, see `docs/PLAN.md` (milestones and the scheme contract), `docs/API_SURFACE.md`
(headline declarations and status) and `docs/DEVELOPMENT.md` (design and specification
quirks).

## Build and run

```bash
./scripts/setup_lean_env.sh
source ~/.elan/env
lake exe cache get              # Mathlib build cache (blocked in some cloud sessions)
lake build
lake build MAYO.Parameters   # one module
.lake/packages/assay/gates/axiom_audit.sh MAYO
lake env lean scripts/HeadlineStatements.lean
./scripts/fetch_kat.sh          # the official KATs into kat/reference/, SHA-256 checked
lake exe kat                    # KAT_KEYGEN_TESTS, KAT_SIGN_TESTS, KAT_VERIFY_TESTS,
                                #   KAT_REJECT_TESTS, KAT_FIRST, KAT_FILES=MAYO_1,...
./scripts/build_reference.sh    # the reference, under ASan and UBSan, into .lake/reference/
lake exe diff                   # differential tests against it (DIFF_CASES, DIFF_FILES, ...)
```

**Dependencies.** `lakefile.lean` requires Assay at a pinned commit; Mathlib and VCVio come
through it. To move them, bump Assay first, then this pin, keep `lean-toolchain` equal to
Assay's, and pin the workflow in `.github/workflows/lean4-build.yml` to the same commit.

Before committing any `.lean` file, build that module with `lake build <Module.Path>`.

## Source layout

```
MAYO.lean                Root import file
MAYO/
  Parameters.lean        The four round-3 parameter sets; sizes proved equal to the reference's constants and the specification's table
  Field.lean             GF(16) (Assay's field4) one element per byte: product table, nibble decode and encode, axpy
  KeyGen.lean            Key generation (executable): SHAKE256 for seed_pk and O, AES-128-CTR for P1 and P2, P3 = Upper(O^T (P1 O + P2))
  Whipping.lean          The tails of f(z) and the whipping schedules; multiplication by z^e (the matrices E_ij)
  Sign.lean              Signing (executable): salt, t and Lambda, the linear system with L folded into M_0, SampleSolution checked, retries
  Verify.lean            Verification (executable): P*(s) + L(Lambda, s) = t
  FieldModel.lean        Bytes as elements of GF(16) (val); the table product, axpy and addInto (proofs)
  Model.lean             m-vectors, dot products, E_ij as powers of z mod f(z), P1 x, L (proofs)
  KeyGenModel.lean       Key generation's P3 is Assay's publicP3 (proofs)
  VerifyModel.lean       evalPublicMap is Assay's whipped map plus the linear term (proofs)
  SignModel.lean         The signer's linear system; A x = y puts the signature points on t (proofs)
  Correctness.lean       Honest signatures verify, every parameter set (proofs)
  Security.lean          EUF-NMA in the random-oracle model ≤ (q + 1) · inverting the public map at a uniform h
  Unforgeable.lean       EUF-CMA under the named simulator assumption SimulatesSigner, plus a digest collision
  KatScheme.lean         The parameter sets as Assay signature schemes, for the known-answer and differential tests
scripts/
  setup_lean_env.sh      Lean environment setup
  HeadlineStatements.lean Headline statement freeze
  KnownAnswerTests.lean  Known-answer tests (`lake exe kat`) on Assay's runner
  Differential.lean      Differential tests against the reference (`lake exe diff`) on Assay's runner
  fetch_kat.sh           Fetches NIST's round-3 package and unpacks its KATs, SHA-256 checked
  build_reference.sh     Unpacks the reference from the same package, builds its drivers under ASan and UBSan
differential/
  api.h, mayo_nist_api.c The reference behind the NIST signature API, for Assay's driver
docs/
  PLAN.md                Target and milestones
  API_SURFACE.md         Headline declarations and status
  DEVELOPMENT.md         Design and specification quirks
```

## Conventions

- `autoImplicit := false`; import only the Mathlib modules needed, never `import Mathlib`.
- Every file under `MAYO/` starts with `module`, imports its API with `public import`,
  and opens `@[expose] public section`. `scripts/*.lean` are not modules.
- One commit per completed work unit; every commit builds.
- No `axiom`, no `sorry`. Cryptographic assumptions are `Prop`-valued hypotheses.
- Generic results go upstream: a lemma that does not mention MAYO belongs in Assay, a
  generic primitive (a block cipher, a hash, a generator) in VCVio's `VCVio/Algorithms/`.
- Names describe content, never provenance: no workstream, phase, audit, step, session or
  temporary markers in identifiers (Assay's `gates/check_naming.sh` in CI).
- Executable code on byte arrays; each executable function is proved equal to a
  mathematical specification or listed as tested only in `docs/API_SURFACE.md`.

## Absolute policies

- **Security-by-docstring prohibition.** An identifier named after a security property must
  prove it or carry it as an explicit hypothesis.
- **Release messaging.** Every external claim states the result's status from
  `docs/API_SURFACE.md`: Proved, Proved under assumption (name the assumption), Statement
  only (never cited), Tested.
- **Pull requests.** No agent-session URLs in PR bodies or review comments.
- **Findings about the reference.** A crash, an out-of-bounds access or a divergence from the
  specification is reported to the maintainer before anything else, and stays out of public
  repositories until its disclosure.

## Pre-merge checks

CI calls Assay's reusable workflow `assay-gates.yml` with roots `MAYO`: the build
without warnings, no `sorry`, no `axiom` declarations, manifest drift, hypothesis
consumption, the axiom audit, the headline statement freeze, the naming rule on new
declarations, the known-answer tests (`lake exe kat`) and the differential tests against the
reference built under the sanitizers (`lake exe diff`).
