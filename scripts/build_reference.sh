#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
#
# Unpack the MAYO round-3 reference implementation from NIST's submission package (the one
# scripts/fetch_kat.sh takes the known-answer tests from, pinned by its SHA-256) into
# .lake/reference/src, and build, per parameter set, Assay's driver of the NIST signature API
# (differential/nist_sign_driver.c of the pinned Assay) with the reference's sources as its
# CMake reference build compiles them (MAYO_BUILD_TYPE_REF, dynamic parameters, the NIST
# generator of src/common/randombytes_ctrdrbg.c), through differential/mayo_nist_api.c, under
# AddressSanitizer and UBSan, as .lake/reference/<set>. `lake exe diff` runs them.
#
# Usage (from the repository root): scripts/build_reference.sh
set -euo pipefail

PACKAGE_URL="https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/MAYO.zip"
PACKAGE_SHA256="aeadab9e7a9262bf43a1b763f49043cae842bb3179fd0d7c4f067b72eeb16eeb"
REF_SUBDIR="MAYO/Reference_Implementation"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/.lake/reference"
SRC="$OUT/src"
DRIVER="$ROOT/.lake/packages/assay/differential/nist_sign_driver.c"
CC="${CC:-cc}"
FLAGS=(-O1 -g -std=gnu11 -fsanitize=address,undefined -fno-sanitize-recover=all
  -fno-omit-frame-pointer -DMAYO_BUILD_TYPE_REF -DENABLE_PARAMS_DYNAMIC)

[ -f "$DRIVER" ] || { echo "missing $DRIVER: run lake build first" >&2; exit 1; }

stamp="$SRC/.package-sha256"
if ! { [ -f "$stamp" ] && [ "$(cat "$stamp")" = "$PACKAGE_SHA256" ]; }; then
  work="$(mktemp -d)"
  trap 'rm -rf "$work"' EXIT
  curl -fsSL --retry 3 -o "$work/package.zip" "$PACKAGE_URL"
  echo "$PACKAGE_SHA256  $work/package.zip" | sha256sum -c --quiet -
  unzip -q "$work/package.zip" "$REF_SUBDIR/*" -d "$work/unpacked"
  rm -rf "$SRC"
  mkdir -p "$SRC"
  cp -R "$work/unpacked/$REF_SUBDIR/." "$SRC/"
  echo "$PACKAGE_SHA256" > "$stamp"
fi

# A size from the reference's api.h of one parameter set.
size() { awk -v k="$2" '$1 == "#define" && $2 == k { print $3 }' "$SRC/src/mayo_$1/api.h"; }

for i in 1 2 3 5; do
  "$CC" "${FLAGS[@]}" -DASSAY_MAYO_PARAMS="MAYO_$i" \
    -DASSAY_PK_BYTES="$(size "$i" CRYPTO_PUBLICKEYBYTES)" \
    -DASSAY_SK_BYTES="$(size "$i" CRYPTO_SECRETKEYBYTES)" \
    -DASSAY_SIG_BYTES="$(size "$i" CRYPTO_BYTES)" \
    -I"$ROOT/differential" -I"$SRC/include" -I"$SRC/src" -I"$SRC/src/common" \
    -I"$SRC/src/generic" -o "$OUT/MAYO_$i" "$DRIVER" "$ROOT/differential/mayo_nist_api.c" \
    "$SRC/src/mayo.c" "$SRC/src/params.c" "$SRC/src/arithmetic.c" \
    "$SRC"/src/common/{randombytes_ctrdrbg,aes_c,aes128ctr,fips202,mem}.c
  echo "built $OUT/MAYO_$i"
done
