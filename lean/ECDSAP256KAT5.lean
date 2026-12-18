-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Generated from hashed sources (see ground-truths/ECDSAP256KAT.provenance.json); do not edit.
import ECDSAP256
import ECDSAP256Vectors
import ECDSAP256KAT4

namespace ECDSAP256.KAT
open ECDSAP256 ECDSAP256.Vectors

/-! ## RFC 6979 A.2.5 "test": DRBG steps f-g -/
theorem drbgK2_test : drbgK2 x_rfc h1_test = K2_test := by
  unfold drbgK2
  rw [drbgK1_test, drbgV1_test]
  decide +kernel
theorem drbgV2_test : drbgV2 x_rfc h1_test = V2_test := by
  unfold drbgV2
  rw [drbgK2_test, drbgV1_test]
  decide +kernel

end ECDSAP256.KAT
