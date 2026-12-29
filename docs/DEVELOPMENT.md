# Design

How the model is organised, which parts are executable and which are specifications, and
each place where the specification document, the reference code and the model disagree.

## Parameters

`MAYO/Parameters.lean` stores each parameter set's `n`, `m`, `o`, `k` and its salt and
digest lengths, and computes every byte size from them with the formulas of the
specification's § 2.1.1. `sizes_eq_reference` checks them against the reference's
`include/mayo_constants.h`, and `sizes_eq_table` against Table 2.1. The table gives the
expanded keys in kilobytes rounded up (`MAYO_3`'s expanded public key is 379,134 bytes, which
the table prints as 371 KB).

## Known-answer tests

The official KATs ship in NIST's package, so `scripts/fetch_kat.sh` downloads the package
(pinned by SHA-256) and unpacks `MAYO/KAT/PQCsignKAT_<sk bytes>_<set>.rsp`, checking each file
against its own SHA-256. The files keep the reference's names, so the runner reads them from
`kat/reference/` directly.

## Specification quirks

| Where | Document says | Reference does | The model follows |
|-------|---------------|----------------|-------------------|
| Signed message `sm` (NIST API) | not specified | `crypto_sign` writes the signature, then the message (`mayo_sign`, `src/mayo.c`) | the reference: the runner's schemes declare `signedLayout := .signatureFirst` (Assay's `Rsp.SignedLayout`) |

## Key generation

`MAYO/KeyGen.lean` follows `mayo_keypair_compact`. Elements of `GF(16)` are stored one per byte
(`MAYO/Field.lean`), and a batch of `m` matrices entry by entry, each entry `m` consecutive
elements: the reference's packed `m`-vectors are `m/2` bytes with coordinate `2j` in the low
nibble of byte `j`, so decoding the whole AES-CTR stream nibble by nibble gives exactly this
layout (every parameter set has even `m`). `P₁` is upper triangular and read without its
transpose in `P₁ O`, as `P1_times_O` does; `Upper` adds entry `(b, a)` into `(a, b)` for
`a < b`.

## Signing and verification

`MAYO/Sign.lean` follows Algorithm 7 on the compact secret key, as `mayo_sign_signature` does
(it expands the key without materialising `L`; the model computes `L` once per signature, which
gives the same system). Matrices with `m` rows are stored column by column, each column an
`m`-vector, so every `E_{ij}` acts on whole columns by `mulZPow`. The whipping schedules are the
reference's `WHIP_POS_*` tables, which give each label's position; `whipExponent` reads them
symmetrically.

`SampleSolution` is the specification's Algorithm 2 with Algorithm 1's elimination. Its output
does not depend on how the elimination is scheduled: when `A` has rank `m`, it is `r` plus the
unique solution of `A x' = y - A r` that is zero off the pivot columns of `A`'s reduced row
echelon form. So the model's straightforward elimination agrees with the reference's
constant-time one.

`Λ` uses AES-128 in counter mode with a nonzero IV, the counter XORed into it (the specification
§ 2.1.3; the reference's `derive_lambda` XORs a 32-bit big-endian counter into the last four
bytes, the same for fewer than 2³² blocks). VCVio's `Rijndael.ctrKeystream` adds the counter to
the IV, which differs once the IV's low bytes carry, so the model uses VCVio's
`Rijndael.ctrXorKeystream`, the variant with the counter XORed into the block.

Verification follows Algorithm 8, through `w_j = P s_j` for the upper-triangular
`P = [[P₁, P₂], [0, P₃]]`, as the reference's `eval_public_map` does: `uᵢⱼ = sᵢ · wⱼ + sⱼ · wᵢ`.

## Differential tests

`scripts/build_reference.sh` compiles the reference as its CMake reference build does
(`MAYO_BUILD_TYPE_REF`, dynamic parameters, the NIST generator of
`src/common/randombytes_ctrdrbg.c`), with Assay's driver of the NIST API. The reference's
`crypto_sign` and `crypto_sign_open` take `size_t` lengths where the driver passes
`unsigned long long`, so `differential/mayo_nist_api.c` calls `mayo_sign` and `mayo_open`
itself and converts the lengths; it is the reference's `src/mayo_<i>/api.c` otherwise.

## Proofs

A byte stands for the element of `GF(16)` of its low nibble (`MAYO.val`, on Assay's `field4`).
The executable `gmul`, `axpy` and `encode` mask their inputs to the low nibble, which changes
nothing on the reduced bytes the scheme produces, so that the field lemmas hold for every byte;
`Reduced` bytes (below `16`) are equal when their elements are.

The signer accepts a solution of `SampleSolution` only after checking `A x = y` (`signAttempt`),
so correctness needs no proof of the elimination: `SampleSolution` returns a solution whenever
`A` has rank `m` (the known-answer tests never see the check fail). Each attempt is one
counter's run, and `sign` takes the first that succeeds, which is the reference's loop.

Matrices with `m` rows are `m`-vectors per column (`ParamSet.mvec`); `mulZ` is multiplication by
`z` modulo `f(z)`, a linear map on them, and `E_{ij}` its power `whipExponent k i j`
(`ParamSet.whipMap`), symmetric in `i`, `j`. With these, the verifier computes Assay's whipped
map plus the linear term, `whippedEval` and `linearTerm`, of the public system of `O`, `P₁`,
`P₂` (`P₃` is `publicP3`), and the signer's linear system is the trapdoor of
`Assay.Multivariate.Whipped`: in characteristic two, `A x = y` puts the signature points
`(vᵢ + O xᵢ, xᵢ)` on `t`.

The security proofs follow the UOV model's. The outer hash `h = SHAKE256(SHAKE256(M) ‖ salt)` is
the random oracle; it fixes both `t` and the seed of `Λ`, so the no-message bound reduces to
inverting the public map with its linear term at a uniform `h`, and the signing simulator
draws the seed of `Λ` with the signature, computes `t = P*(s) + L(Λ, s)` and programs
`h = t ‖ seed`. The inner hash `SHAKE256(M)` is an ordinary function: a programmed input is a
signed message's digest and its salt, so the forgery's hash input can only meet one through a
collision of the digest, which `collisionFinder` outputs. In the random-oracle scheme the salt
is uniform; the reference derives it as `SHAKE256(SHAKE256(M) ‖ R ‖ seed_sk)` from a fresh
`R` (`sign_eq_signDigest`). As for round-3 UOV, the signer retries with the salt fixed, so the
chosen-message bound keeps the simulator assumption `SimulatesSigner` named.
