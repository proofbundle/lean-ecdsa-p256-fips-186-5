-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Generated from hashed sources (see ground-truths/ECDSAP256KAT.provenance.json); do not edit.
import ECDSAP256
import ECDSAP256Vectors

namespace ECDSAP256.KAT
open ECDSAP256 ECDSAP256.Vectors

/-! ## RFC 6979 A.2.5 "test", SHA-256: DRBG steps a-e (RFC 6979 §3.2) -/
theorem sha_test : Sha.sha256 msg_test = h1_test := by decide +kernel
theorem drbgK1_test : drbgK1 x_rfc h1_test = K1_test := by decide +kernel
theorem drbgV1_test : drbgV1 x_rfc h1_test = V1_test := by
  unfold drbgV1
  rw [drbgK1_test]
  decide +kernel

end ECDSAP256.KAT
