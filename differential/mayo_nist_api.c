/*
 * assay-mayo - MAYO signatures on the Assay library
 * Copyright (C) 2026  swva-technologies
 * MIT License; see LICENSE.
 *
 * The NIST signature API of api.h over the reference's mayo_keypair, mayo_sign and mayo_open,
 * as the reference's src/mayo_<i>/api.c calls them in its reference build (dynamic
 * parameters), with the lengths converted between unsigned long long and size_t.
 */

#include <stddef.h>

#include <mayo.h>

#include "api.h"

#define ASSAY_PARAMS (&ASSAY_MAYO_PARAMS)

int crypto_sign_keypair(unsigned char *pk, unsigned char *sk) {
  return mayo_keypair(ASSAY_PARAMS, pk, sk);
}

int crypto_sign(unsigned char *sm, unsigned long long *smlen, const unsigned char *m,
                unsigned long long mlen, const unsigned char *sk) {
  size_t len = 0;
  int ret = mayo_sign(ASSAY_PARAMS, sm, &len, m, (size_t)mlen, sk);
  *smlen = len;
  return ret;
}

int crypto_sign_open(unsigned char *m, unsigned long long *mlen, const unsigned char *sm,
                     unsigned long long smlen, const unsigned char *pk) {
  size_t len = 0;
  int ret = mayo_open(ASSAY_PARAMS, m, &len, sm, (size_t)smlen, pk);
  *mlen = len;
  return ret;
}
