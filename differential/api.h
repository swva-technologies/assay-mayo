/*
 * assay-mayo - MAYO signatures on the Assay library
 * Copyright (C) 2026  swva-technologies
 * MIT License; see LICENSE.
 *
 * The NIST signature API over the MAYO round-3 reference implementation, for Assay's
 * differential driver, with the driver's `unsigned long long` lengths. The parameter set is
 * chosen at compile time: ASSAY_MAYO_PARAMS names the reference's parameter structure (MAYO_1,
 * MAYO_2, MAYO_3 or MAYO_5), and ASSAY_PK_BYTES, ASSAY_SK_BYTES, ASSAY_SIG_BYTES give its sizes
 * (the reference's src/mayo_<i>/api.h).
 */

#ifndef ASSAY_MAYO_API_H
#define ASSAY_MAYO_API_H

#define CRYPTO_PUBLICKEYBYTES ASSAY_PK_BYTES
#define CRYPTO_SECRETKEYBYTES ASSAY_SK_BYTES
#define CRYPTO_BYTES ASSAY_SIG_BYTES

int crypto_sign_keypair(unsigned char *pk, unsigned char *sk);
int crypto_sign(unsigned char *sm, unsigned long long *smlen, const unsigned char *m,
                unsigned long long mlen, const unsigned char *sk);
int crypto_sign_open(unsigned char *m, unsigned long long *mlen, const unsigned char *sm,
                     unsigned long long smlen, const unsigned char *pk);

#endif
