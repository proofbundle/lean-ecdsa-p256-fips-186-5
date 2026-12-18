# ECDSA P-256 in Lean 4

ECDSA over the NIST P-256 curve (FIPS 186-5, SP 800-186) with deterministic nonces from RFC 6979, written in Lean 4 (v4.34.0) without Mathlib.

## What is proved

58 theorems:

- 27 known-answer theorems (`lean/ECDSAP256KAT1.lean` through `lean/ECDSAP256KAT9.lean`):
  - RFC 6979 A.2.5, SHA-256, messages "sample" and "test": the message hash, each HMAC-DRBG step, the nonce k, the signature (r, s), and that `verify` accepts that signature.
  - ACVP FIPS 186-5 sigGen, test group 14, cases 131 and 132: (r, s) from the given k, and that `verify` accepts it.
  - The public keys of the RFC 6979 and ACVP key pairs, computed with the Jacobian ladder and with the affine ladder.
- 31 arithmetic lemmas on natural numbers (`lean/ECDSAP256Arith.lean`).

The test values and where each comes from are in `lean/ECDSAP256Vectors.lean` and `ground-truths/ECDSAP256KAT.provenance.json`.

## What is not proved

- That `verify` rejects an invalid signature. Every verification theorem here shows a valid signature being accepted.
- Anything about inputs other than the test values above.

## Axiom audit

`records/2026-11-14_axiom-audit-p256.out` is the output of `records/2026-11-14_axiom-audit-p256.lean`, which runs `#print axioms` on all 58 theorems. Each line reads `does not depend on any axioms`.

On 17 December 2026 the library was built from scratch (`records/2026-12-17_lake-build.txt`, exit 0) and the audit run again. `records/2026-12-17_axiom-audit-p256_rerun.out` is identical to the November output.

Those runs were on the sources at commit `b092196`. Later commits change comments and README text only.

## Ground truth

`ground-truths/` holds FIPS 186-5, SP 800-186, RFC 6979 and the ACVP ECDSA sigGen test file, with their SHA-256 digests in `SOURCES.sha256`. Files headed "Generated" in `lean/` were written by scripts that are not in this repository; the theorems check their values.

## Build

```
lake build
lake env lean records/2026-11-14_axiom-audit-p256.lean
```

## License

Apache-2.0 OR MIT, at your choice; the texts are in `LICENSE-APACHE` and `LICENSE-MIT`. The documents in `ground-truths/` are published by NIST and the IETF, keep their publishers' terms, and are not covered by this license.
