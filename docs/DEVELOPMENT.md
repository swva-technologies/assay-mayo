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
