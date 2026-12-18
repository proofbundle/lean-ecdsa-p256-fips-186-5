-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Generated from hashed sources (see ground-truths/ECDSAP256KAT.provenance.json); do not edit.
import ECDSAP256
import ECDSAP256Vectors

namespace ECDSAP256.KAT
open ECDSAP256 ECDSAP256.Vectors

/-! ## RFC 6979 A.2.5 "sample", SHA-256: DRBG steps a-e (RFC 6979 §3.2) -/
theorem sha_sample : Sha.sha256 msg_sample = h1_sample := by decide +kernel
theorem drbgK1_sample : drbgK1 x_rfc h1_sample = K1_sample := by decide +kernel
theorem drbgV1_sample : drbgV1 x_rfc h1_sample = V1_sample := by
  unfold drbgV1
  rw [drbgK1_sample]
  decide +kernel

end ECDSAP256.KAT
