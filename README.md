# ECDSA over P-256 with RFC 6979 nonces in Lean 4, closed by kernel computation

ECDSA over P-256 (secp256r1) as specified in FIPS 186-5 and SP 800-186, with deterministic nonces per RFC 6979, implemented in Lean 4 (v4.34.0) with no Mathlib dependency. Every result in this repository is a theorem checked by the Lean kernel.

## Result

All 58 audited declarations depend on no axioms.

[`records/2026-11-14_axiom-audit-p256.out`](records/2026-11-14_axiom-audit-p256.out) is the audit of 14 November 2026, produced by [`records/2026-11-14_axiom-audit-p256.lean`](records/2026-11-14_axiom-audit-p256.lean), which imports all sixteen modules of `lean/` and prints the axiom dependencies of every theorem in them.

On 17 December 2026 the library was rebuilt from these sources (18 jobs, exit 0: [`records/2026-12-17_lake-build.txt`](records/2026-12-17_lake-build.txt)) and the same driver rerun. Its output, [`records/2026-12-17_axiom-audit-p256_rerun.out`](records/2026-12-17_axiom-audit-p256_rerun.out), is byte-identical to the 14 November output: SHA-256 `075f4238adf10360fcf9f2ae4bf3a1fa7fe7a4ab58c551495361812c5d5af764`.

## Library

`ECDSAP256Params`, `ECDSAP256TablesA`, `ECDSAP256TablesX` — curve parameters and tables.

`ECDSAP256Sha256` — the SHA-256 used for message hashing and the RFC 6979 HMAC-DRBG.

`ECDSAP256Arith`, `ECDSAP256` — field and scalar arithmetic, point arithmetic by Jacobian and affine ladders, signing and verification.

`ECDSAP256Vectors`, `ECDSAP256KAT1` … `ECDSAP256KAT9` — known-answer theorems. RFC 6979 A.2.5 "sample" and "test": the message hash, every HMAC-DRBG checkpoint, k, (r, s) and verifier acceptance. ACVP FIPS 186-5 sigGen cases. Public keys computed by both ladders.

## Ground truth

`ground-truths/` holds NIST FIPS 186-5, NIST SP 800-186, RFC 6979 and the ACVP ECDSA SigGen (FIPS 186-5) projection, with their SHA-256 digests in `SOURCES.sha256` and per-vector provenance in the `.provenance.json` files.

## Build

```
lake build
lake env lean records/2026-11-14_axiom-audit-p256.lean
```

Toolchain is pinned in `lean-toolchain`.

## Dates

Sources carry their original dates of October 2026. `MANIFEST.tsv` lists SHA-256, SHA3-384 and BLAKE3 for every file; `MANIFEST.tsv.ots` is an OpenTimestamps proof over it.

## License

GPL-3.0-or-later.

ProofBundle
