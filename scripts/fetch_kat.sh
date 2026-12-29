#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
#
# Known-answer tests of MAYO round 3 into kat/reference/PQCsignKAT_<sk bytes>_<set>.rsp.
#
# The KATs are in NIST's round-3 submission package (MAYO/KAT/, 4 parameter sets x 100 tests),
# which this script downloads, pinned by SHA-256, and unpacks; each .rsp file is checked
# against its SHA-256 too. KAT_SETS=MAYO_1,MAYO_2,... picks parameter sets.
set -euo pipefail

PACKAGE_URL="https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/MAYO.zip"
PACKAGE_SHA256="aeadab9e7a9262bf43a1b763f49043cae842bb3179fd0d7c4f067b72eeb16eeb"

# Parameter set, its .rsp file, and the file's SHA-256.
SETS="
MAYO_1 PQCsignKAT_24_MAYO_1.rsp 4b25af7e1aadcf28831abe0627170b39cf45f603ced5a52ba2e0655d7e638497
MAYO_2 PQCsignKAT_24_MAYO_2.rsp a4776e43ec93464a190d719ac9328873c034b9f4489c8835b169a59354367a9e
MAYO_3 PQCsignKAT_32_MAYO_3.rsp aa4b05c9f6b974ec3ad0f73bcbd4785c170786ed9f04d5ff02c38847344ff584
MAYO_5 PQCsignKAT_40_MAYO_5.rsp 7ab823a8282c2ff56a65e46c686707b74c239223f6dad9d2f023568cfb603a51
"

dest="kat/reference"
want="${KAT_SETS:-}"
selected() { [ -z "$want" ] || [[ ",$want," == *",$1,"* ]]; }

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$dest"

package_fetched=0
count=0
while read -r name rsp sha; do
  [ -n "$name" ] || continue
  selected "$name" || continue
  out="$dest/$rsp"
  if ! { [ -f "$out" ] && echo "$sha  $out" | sha256sum -c --quiet - 2>/dev/null; }; then
    if [ "$package_fetched" = 0 ]; then
      curl -fsSL --retry 3 -o "$work/package.zip" "$PACKAGE_URL"
      echo "$PACKAGE_SHA256  $work/package.zip" | sha256sum -c --quiet -
      package_fetched=1
    fi
    unzip -p "$work/package.zip" "MAYO/KAT/$rsp" > "$out"
    unzip -p "$work/package.zip" "MAYO/KAT/${rsp%.rsp}.req" > "$dest/${rsp%.rsp}.req"
    echo "$sha  $out" | sha256sum -c --quiet -
  fi
  count=$((count + 1))
done <<< "$SETS"
echo "kat/reference holds $count official .rsp files (SHA-256 checked)"
