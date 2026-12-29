# Plan

## Target

| Item | Value |
|------|-------|
| Reference | NIST's round-3 submission package [`MAYO.zip`](https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/MAYO.zip), SHA-256 `aeadab9e7a9262bf43a1b763f49043cae842bb3179fd0d7c4f067b72eeb16eeb`; `MAYO/Reference_Implementation/` |
| Specification | `MAYO/Supporting_Documentation/mayo_specification.pdf` in the same package, SHA-256 `1fc7561dc8ffdbe36c101b985266e4d3c8aa88fa580e18ead215a80ac7bb371f` (round 3; changes in `round3_changes.pdf`) |
| Known-answer tests | `MAYO/KAT/` in the package: 4 parameter sets × 100 tests, identical to the copies under the reference and optimised implementations; `scripts/fetch_kat.sh` unpacks them and checks each file's SHA-256 |
| Parameter sets | `MAYO_1` (n = 88, m = 80, o = 8, k = 10), `MAYO_2` (86, 64, 13, 5), `MAYO_3` (118, 108, 10, 11), `MAYO_5` (154, 142, 12, 12), all over `GF(16)` |

## The scheme contract

A scheme joins Assay when this repository has (Assay `docs/DEVELOPMENT.md` § 4.5):

| # | Item | Status |
|---|------|--------|
| 1 | A pinned target (above) | done |
| 2 | The pinned chain: Assay at a commit, `lean-toolchain` equal to Assay's | done |
| 3 | Parameter sets as data, sizes proved equal to the specification's tables | done (`sizes_eq_reference`, `sizes_eq_table`) |
| 4 | Executable key generation, signing and verification on byte arrays | done |
| 5 | All official known-answer tests reproduced through `Assay.Kat.Runner` | done (400) |
| 6 | Specification quirks recorded (`docs/DEVELOPMENT.md`) | started |
| 7 | Bridge theorems, or each executable function listed as tested only | bridges for verification and the signer's system (M3); the rest listed as tested |
| 8 | Correctness: honest signatures verify, for every parameter set | done (`verify_sign_of_mem`) |
| 9 | Security: the scheme's notion as a bound on a named reduction under named assumptions | done: EUF-NMA proved; EUF-CMA under the named assumption `SimulatesSigner` |
| 10 | The shared gates in CI (`assay-gates.yml`) | done |
| 11 | Differential tests against the reference (`Assay.Kat.Differential`, the `differential-command` of the gates) | done (`lake exe diff`) |

## Milestones

One pull request per milestone, each with every test passing locally.

- **M0 scaffold**: the template, the four parameter sets with their sizes proved equal to
  the reference's constants and the specification's Table 2.1, the KATs fetched and SHA-256
  checked, their layout checked in CI.
- **M1 key generation**: `GF(16)` vectors and matrices in nibbles (Assay's `BinaryField`),
  SHAKE256 and the AES-128-CTR expansion of `P₁`, `P₂` (VCVio), `O` and `P₃`; every KAT key
  pair.
- **M2 signing and verification**: the whipped map `P*` with the matrices `E` of `f(z)` and
  the whipping schedule, the linear term `L(Λ, s)` (new in round 3), the solution sampler with
  the reference's echelon form and its retries; every KAT signature, verification and
  rejection cases.
- **M3 bridge and correctness** (done): the byte-level functions compute Assay's
  `Multivariate` public system and the whipped map (`Assay.Multivariate.Whipped`); honest
  signatures verify (`verify_sign_of_mem`).
- **M4 security** (done): EUF-NMA with `h = SHAKE256(SHAKE256(M) ‖ salt)` as a random oracle,
  reduced to inverting the public map at a uniform `h` (`prEvent_nmaExperiment_le`); EUF-CMA
  under the named simulator assumption `SimulatesSigner`, plus a collision of the message
  digest found by a named finder (`unforgeableAdvantage_le`). MAYO keeps the salt when a
  signing attempt fails and retries the sampler's randomness, as round-3 UOV does, so no
  statistical simulator exists and the assumption stays named.
- **M5 differential tests** (done) against the reference built under ASan and UBSan
  (`scripts/build_reference.sh`, `lake exe diff`).
