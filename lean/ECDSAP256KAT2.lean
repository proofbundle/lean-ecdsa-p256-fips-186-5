-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Generated from hashed sources (see ground-truths/ECDSAP256KAT.provenance.json); do not edit.
import ECDSAP256
import ECDSAP256Vectors
import ECDSAP256KAT1

namespace ECDSAP256.KAT
open ECDSAP256 ECDSAP256.Vectors

/-! ## RFC 6979 A.2.5 "sample": DRBG steps f-g -/
theorem drbgK2_sample : drbgK2 x_rfc h1_sample = K2_sample := by
  unfold drbgK2
  rw [drbgK1_sample, drbgV1_sample]
  decide +kernel
theorem drbgV2_sample : drbgV2 x_rfc h1_sample = V2_sample := by
  unfold drbgV2
  rw [drbgK2_sample, drbgV1_sample]
  decide +kernel

end ECDSAP256.KAT
