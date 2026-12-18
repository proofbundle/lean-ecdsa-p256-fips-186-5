-- SPDX-License-Identifier: Apache-2.0 OR MIT
import ECDSAP256Params
import ECDSAP256Sha256
/-!
# ECDSA over NIST P-256 (FIPS 186-5 §6.4, SEC 1 §2.3, RFC 6979 §3.2) — executable specification

Prelude only: field elements, scalars, points, signatures and decoding results are own structures over
`Nat`; every field operation carries its explicit `% p`. The inverse is Fermat's `x^(p-2)` by binary
exponentiation over the bits of the exponent (`/ 2`, `% 2`; fuel 256), the square root is `x^((p+1)/4)`
(valid because `p ≡ 3 (mod 4)`). Point arithmetic is affine with the general doubling slope
`(3x² + a)/(2y)` and the `a = -3` specialisation `3(x-1)(x+1)/(2y)`. Scalar multiplication is a
left-to-right double-and-add ladder parametrized over abstract doubling/addition functions (`ladderF`)
so that its unfolding lemmas never make the kernel unfold an inversion on a symbolic point; it is
instantiated twice: `scalarMulAff` with the affine formulas (the reference, one inversion per step) and
`scalarMul` with Jacobian coordinates (one inversion at the end), which is what signing and verification
use because a 256-bit affine ladder costs about ten seconds of kernel time. The nonce is
the RFC 6979 HMAC-SHA-256 DRBG (`generateK`, loop bounded by fuel; the loop is likewise parametrized
over the HMAC, `genLoopF`). Message hashing uses `ECDSAP256.Sha.sha256` on `List Byte`.
No pattern-match arm is a catch-all `_` over several constructors.
-/

namespace ECDSAP256
-- `Byte`, `bytesOf`, `takeN`, `dropN`, `zeros` are those of the SHA-256 module.
export Sha (Byte bytesOf takeN dropN zeros)

/-! ## Domain parameters (generated from NIST SP 800-186, see `ECDSAP256Params`) -/
def p : Nat := Params.p
def a : Nat := Params.a
def b : Nat := Params.b
def Gx : Nat := Params.Gx
def Gy : Nat := Params.Gy
def n : Nat := Params.n

/-! ## Field elements modulo `p` and scalars modulo `n` -/

/-- An element of GF(p): intended `v < p` (`Fp.wf`). -/
structure Fp where
  v : Nat

/-- A scalar modulo the group order: intended `v < n` (`Fn.wf`). -/
structure Fn where
  v : Nat

def Fp.wf (x : Fp) : Prop := x.v < p
def Fn.wf (x : Fn) : Prop := x.v < n

instance : DecidableEq Fp := fun x y =>
  if h : x.v = y.v then isTrue (by cases x; cases y; cases h; rfl)
  else isFalse (fun e => h (congrArg Fp.v e))

instance : DecidableEq Fn := fun x y =>
  if h : x.v = y.v then isTrue (by cases x; cases y; cases h; rfl)
  else isFalse (fun e => h (congrArg Fn.v e))

/-- `powModAux m fuel base e acc`: square-and-multiply over the bits of `e` (`e % 2`, `e / 2`), all
products reduced modulo `m`; `fuel` bounds the number of bits processed. -/
def powModAux (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f+1, base, e, acc =>
    powModAux m f ((base * base) % m) (e / 2) (if e % 2 = 1 then (acc * base) % m else acc)

/-- `base^e mod m` for exponents below `2^256`. -/
def powMod (m base e : Nat) : Nat := powModAux m 256 (base % m) e (1 % m)

namespace Fp
def zero : Fp := ⟨0⟩
def one : Fp := ⟨1⟩
def ofNat (k : Nat) : Fp := ⟨k % p⟩
def add (x y : Fp) : Fp := ⟨(x.v + y.v) % p⟩
def neg (x : Fp) : Fp := ⟨(p - x.v) % p⟩
def sub (x y : Fp) : Fp := ⟨(x.v + (p - y.v)) % p⟩
def mul (x y : Fp) : Fp := ⟨(x.v * y.v) % p⟩
/-- Fermat inverse `x^(p-2)`; `inv 0 = 0`. -/
def inv (x : Fp) : Fp := ⟨powMod p x.v (p - 2)⟩
/-- A square root of `x` when `x` is a quadratic residue: `x^((p+1)/4)`, valid because `p ≡ 3 (mod 4)`. -/
def sqrt (x : Fp) : Fp := ⟨powMod p x.v ((p + 1) / 4)⟩
end Fp

namespace Fn
def ofNat (k : Nat) : Fn := ⟨k % n⟩
def add (x y : Fn) : Fn := ⟨(x.v + y.v) % n⟩
def sub (x y : Fn) : Fn := ⟨(x.v % n + (n - y.v % n)) % n⟩
def mul (x y : Fn) : Fn := ⟨(x.v * y.v) % n⟩
/-- Fermat inverse modulo the prime group order. -/
def inv (x : Fn) : Fn := ⟨powMod n x.v (n - 2)⟩
end Fn

/-! ## Points in affine coordinates -/

inductive Point where
  | inf : Point
  | aff (x y : Fp) : Point

instance : DecidableEq Point := fun P Q =>
  match P, Q with
  | .inf, .inf => isTrue rfl
  | .inf, .aff _ _ => isFalse (fun h => by cases h)
  | .aff _ _, .inf => isFalse (fun h => by cases h)
  | .aff x1 y1, .aff x2 y2 =>
    if h : x1 = x2 ∧ y1 = y2 then
      isTrue (by cases h with | intro h1 h2 => cases h1; cases h2; rfl)
    else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl⟩))

def aF : Fp := ⟨a⟩
def bF : Fp := ⟨b⟩
/-- The base point G. -/
def G : Point := .aff ⟨Gx⟩ ⟨Gy⟩

def Point.wf : Point → Prop
  | .inf => True
  | .aff x y => x.wf ∧ y.wf

/-- `x³ + a·x + b`. -/
def curveRhs (x : Fp) : Fp := Fp.add (Fp.add (Fp.mul (Fp.mul x x) x) (Fp.mul aF x)) bF
/-- `y² = x³ + a·x + b` (both sides reduced). -/
def onCurveAff (x y : Fp) : Bool := Nat.beq (Fp.mul y y).v (curveRhs x).v

def isOnCurve : Point → Bool
  | .inf => true
  | .aff x y => onCurveAff x y

/-- FIPS 186-5 §5.6.2.3.3 full public-key validation for a prime-order curve (h = 1): the key is not
the point at infinity, both coordinates lie in `[0, p-1]` and the point satisfies the curve equation
(the order check `n·Q = O` then holds automatically because the group has prime order `n`). -/
def validPubKey : Point → Bool
  | .inf => false
  | .aff x y => Nat.blt x.v p && Nat.blt y.v p && onCurveAff x y

/-- Doubling of the affine point `(x, y)` with the slope numerator `num` already computed:
`λ = num / (2y)`, `x₃ = λ² - 2x`, `y₃ = λ(x - x₃) - y`; `2P = O` when `y = 0`. -/
def pointDoubleAff (num x y : Fp) : Point :=
  if y.v = 0 then .inf
  else
    let l := Fp.mul num (Fp.inv (Fp.add y y))
    let x3 := Fp.sub (Fp.mul l l) (Fp.add x x)
    .aff x3 (Fp.sub (Fp.mul l (Fp.sub x x3)) y)

/-- Doubling with an abstract slope numerator `num x`. -/
def pointDoubleWith (num : Fp → Fp) : Point → Point
  | .inf => .inf
  | .aff x y => pointDoubleAff (num x) x y

/-- General slope numerator `3x² + a`. -/
def dblNum (x : Fp) : Fp := Fp.add (Fp.mul ⟨3⟩ (Fp.mul x x)) aF
/-- The `a = -3` slope numerator `3(x - 1)(x + 1)`. -/
def dblNumM3 (x : Fp) : Fp := Fp.mul ⟨3⟩ (Fp.mul (Fp.sub x ⟨1⟩) (Fp.add x ⟨1⟩))

/-- Affine doubling with the general slope `(3x² + a)/(2y)`. -/
def pointDouble : Point → Point := pointDoubleWith dblNum
/-- Affine doubling with the `a = -3` slope `3(x-1)(x+1)/(2y)`. -/
def pointDoubleM3 : Point → Point := pointDoubleWith dblNumM3

/-- Affine addition: `λ = (y₂ - y₁)/(x₂ - x₁)`, `x₃ = λ² - x₁ - x₂`, `y₃ = λ(x₁ - x₃) - y₁`;
equal x-coordinates give the doubling (equal points) or `O` (opposite points). -/
def pointAdd : Point → Point → Point
  | .inf, .inf => .inf
  | .inf, .aff x y => .aff x y
  | .aff x y, .inf => .aff x y
  | .aff x1 y1, .aff x2 y2 =>
    if x1.v = x2.v then (if y1.v = y2.v then pointDouble (.aff x1 y1) else .inf)
    else
      let l := Fp.mul (Fp.sub y2 y1) (Fp.inv (Fp.sub x2 x1))
      let x3 := Fp.sub (Fp.sub (Fp.mul l l) x1) x2
      .aff x3 (Fp.sub (Fp.mul l (Fp.sub x1 x3)) y1)

/-- Left-to-right double-and-add over the bits of `k` (bit `i` is `(k / 2^i) % 2`), with abstract
`dbl`/`add` and a fixed second summand `P`; `fuel` is the number of bits processed (from bit
`fuel - 1` down to bit `0`), `acc` the accumulator. The step functions are parameters so that the
one-step unfolding lemmas are checked by the kernel with opaque steps. -/
def ladderF {α β : Type} (dbl : α → α) (add : α → β → α) (P : β) : Nat → Nat → α → α
  | 0, _, acc => acc
  | i+1, k, acc => ladderF dbl add P i k (if (k / 2 ^ i) % 2 = 1 then add (dbl acc) P else dbl acc)

/-- `k·P` with the affine formulas (reference implementation), `k < 2^256`. -/
def scalarMulAff (k : Nat) (P : Point) : Point := ladderF pointDouble pointAdd P 256 k .inf

/-! ### Jacobian coordinates `(X : Y : Z) = (X/Z², Y/Z³)`, `Z = 0` for `O` -/

structure JPoint where
  X : Fp
  Y : Fp
  Z : Fp

def jInf : JPoint := ⟨⟨1⟩, ⟨1⟩, ⟨0⟩⟩

def ofAffine : Point → JPoint
  | .inf => jInf
  | .aff x y => ⟨x, y, ⟨1⟩⟩

/-- Back to affine with one inversion: `(X·Z⁻², Y·Z⁻³)`. -/
def toAffine (Q : JPoint) : Point :=
  if Q.Z.v = 0 then .inf
  else
    let zi := Fp.inv Q.Z
    let zi2 := Fp.mul zi zi
    .aff (Fp.mul Q.X zi2) (Fp.mul Q.Y (Fp.mul zi2 zi))

/-- Jacobian doubling (general `a`): `S = 4XY²`, `M = 3X² + aZ⁴`, `X' = M² - 2S`,
`Y' = M(S - X') - 8Y⁴`, `Z' = 2YZ`; `Z = 0` stays `Z' = 0`. -/
def jDouble (Q : JPoint) : JPoint :=
  let yy := Fp.mul Q.Y Q.Y
  let zz := Fp.mul Q.Z Q.Z
  let S := Fp.mul ⟨4⟩ (Fp.mul Q.X yy)
  let M := Fp.add (Fp.mul ⟨3⟩ (Fp.mul Q.X Q.X)) (Fp.mul aF (Fp.mul zz zz))
  let X3 := Fp.sub (Fp.mul M M) (Fp.add S S)
  ⟨X3, Fp.sub (Fp.mul M (Fp.sub S X3)) (Fp.mul ⟨8⟩ (Fp.mul yy yy)), Fp.mul ⟨2⟩ (Fp.mul Q.Y Q.Z)⟩

/-- Mixed Jacobian + affine addition: `U₂ = xZ²`, `S₂ = yZ³`, `H = U₂ - X`, `R = S₂ - Y`,
`X₃ = R² - H³ - 2XH²`, `Y₃ = R(XH² - X₃) - YH³`, `Z₃ = ZH`; `H = 0` gives the doubling (`R = 0`) or
`O`; `O + P = P` and `Q + O = Q`. -/
def jAddMixed (Q : JPoint) : Point → JPoint
  | .inf => Q
  | .aff x y =>
    if Q.Z.v = 0 then ⟨x, y, ⟨1⟩⟩
    else
      let zz := Fp.mul Q.Z Q.Z
      let U2 := Fp.mul x zz
      let S2 := Fp.mul y (Fp.mul zz Q.Z)
      let H := Fp.sub U2 Q.X
      let R := Fp.sub S2 Q.Y
      if H.v = 0 then (if R.v = 0 then jDouble Q else jInf)
      else
        let HH := Fp.mul H H
        let HHH := Fp.mul HH H
        let V := Fp.mul Q.X HH
        let X3 := Fp.sub (Fp.sub (Fp.mul R R) HHH) (Fp.add V V)
        ⟨X3, Fp.sub (Fp.mul R (Fp.sub V X3)) (Fp.mul Q.Y HHH), Fp.mul Q.Z H⟩

/-- `k·P` for `k < 2^256` (Jacobian ladder, one final inversion). -/
def scalarMul (k : Nat) (P : Point) : Point := toAffine (ladderF jDouble jAddMixed P 256 k jInf)

/-- `P + P + ... + P` (`k` summands), the reference for the ladder. -/
def repeatedAdd : Nat → Point → Point
  | 0, _ => .inf
  | k+1, P => pointAdd (repeatedAdd k P) P

/-- The x-coordinate as a natural number (`0` for `O`). -/
def pointX : Point → Nat
  | .inf => 0
  | .aff x _ => x.v

/-! ## Octet strings -/

def natToBytesAux : Nat → Nat → List Byte → List Byte
  | 0, _, acc => acc
  | l+1, x, acc => natToBytesAux l (x / 256) (⟨x % 256⟩ :: acc)

/-- Big-endian octets of `x`, exactly `len` bytes (`x` taken modulo `256^len`). -/
def natToBytes (len x : Nat) : List Byte := natToBytesAux len x []

def bytesToNatAux : Nat → List Byte → Nat
  | acc, [] => acc
  | acc, byte :: bs => bytesToNatAux (acc * 256 + byte.v) bs

/-- Big-endian octets to a natural number. -/
def bytesToNat (l : List Byte) : Nat := bytesToNatAux 0 l

def allBytesWf : List Byte → Bool
  | [] => true
  | byte :: bs => Nat.blt byte.v 256 && allBytesWf bs

def replicateByte : Nat → Nat → List Byte
  | 0, _ => []
  | k+1, v => ⟨v⟩ :: replicateByte k v

/-! ## SEC 1 §2.3.3 / §2.3.4 point encoding -/

inductive Decoded where
  | fail : Decoded
  | ok (P : Point) : Decoded

instance : DecidableEq Decoded := fun d e =>
  match d, e with
  | .fail, .fail => isTrue rfl
  | .fail, .ok _ => isFalse (fun h => by cases h)
  | .ok _, .fail => isFalse (fun h => by cases h)
  | .ok P, .ok Q =>
    if h : P = Q then isTrue (by cases h; rfl)
    else isFalse (fun e => h (by cases e; rfl))

/-- Uncompressed form `04 || X || Y` (`O` has the single octet `00`). -/
def sec1Uncompressed : Point → List Byte
  | .inf => [⟨0⟩]
  | .aff x y => ⟨4⟩ :: (natToBytes 32 x.v ++ natToBytes 32 y.v)

/-- Compressed form `(02 + (Y mod 2)) || X`. -/
def sec1Compressed : Point → List Byte
  | .inf => [⟨0⟩]
  | .aff x y => ⟨2 + y.v % 2⟩ :: natToBytes 32 x.v

/-- Decompression: `y = sqrt(x³ + ax + b)` with the requested parity; fails unless `y² = x³ + ax + b`
(the right-hand side is a quadratic residue) and the parity matches. -/
def decompress (parity : Nat) (x : Fp) : Decoded :=
  let y0 := Fp.sqrt (curveRhs x)
  let y := if y0.v % 2 = parity then y0 else Fp.neg y0
  match onCurveAff x y && Nat.beq (y.v % 2) parity with
  | true => .ok (.aff x y)
  | false => .fail

def decodeCompressed (parity : Nat) (rest : List Byte) : Decoded :=
  if rest.length = 32 then
    (if bytesToNat rest < p then decompress parity ⟨bytesToNat rest⟩ else .fail)
  else .fail

def decodeUncompressed (rest : List Byte) : Decoded :=
  if rest.length = 64 then
    let x := bytesToNat (takeN 32 rest)
    let y := bytesToNat (dropN 32 rest)
    if x < p then
      (if y < p then
        (match onCurveAff ⟨x⟩ ⟨y⟩ with
         | true => .ok (.aff ⟨x⟩ ⟨y⟩)
         | false => .fail)
      else .fail)
    else .fail
  else .fail

def sec1DecodeWf : List Byte → Decoded
  | [] => .fail
  | byte :: rest =>
    if byte.v = 4 then decodeUncompressed rest
    else if byte.v = 2 then decodeCompressed 0 rest
    else if byte.v = 3 then decodeCompressed 1 rest
    else .fail

/-- Strict SEC 1 decoding of a public key: every octet well-formed, prefix `02`/`03` with 32 further
octets or `04` with 64, coordinates below `p`, point on the curve. The encoding `00` of `O` is rejected
(a public key may not be the point at infinity). -/
def sec1Decode (l : List Byte) : Decoded :=
  match allBytesWf l with
  | true => sec1DecodeWf l
  | false => .fail

/-! ## HMAC-SHA-256 (RFC 2104) and the RFC 6979 §3.2 nonce generator -/

def xorBytesWith (k : Nat) : List Byte → List Byte
  | [] => []
  | byte :: bs => ⟨Sha.xorB byte.v k⟩ :: xorBytesWith k bs

/-- Zero-pad a key of at most 64 octets to the 64-octet SHA-256 block. -/
def padKey64 (key : List Byte) : List Byte := key ++ zeros (64 - key.length)

def hmacSha256 (key msg : List Byte) : List Byte :=
  let k0 := padKey64 key
  Sha.sha256 (xorBytesWith 0x5c k0 ++ Sha.sha256 (xorBytesWith 0x36 k0 ++ msg))

/-- RFC 6979 §2.3.2 for `blen = qlen = 256` (32-octet inputs): the octets as an integer. -/
def bits2int (l : List Byte) : Nat := bytesToNat l
/-- RFC 6979 §2.3.3 with `rlen = 256`. -/
def int2octets (x : Nat) : List Byte := natToBytes 32 x
/-- RFC 6979 §2.3.4. -/
def bits2octets (l : List Byte) : List Byte := int2octets (bits2int l % n)

/-- `1 ≤ k ≤ n - 1`. -/
def inRange (k : Nat) : Bool := Nat.ble 1 k && Nat.blt k n

/-- `select c k fb` is `k` when `c` holds and `fb` otherwise. -/
def select : Bool → Nat → Nat → Nat
  | true, k, _ => k
  | false, _, fb => fb

/-- The loop of RFC 6979 §3.2 step h over an abstract HMAC `hm`: `T = V ← HMAC_K(V)` (one 32-octet
block suffices for `qlen = 256`), accept `k = bits2int T` when `1 ≤ k ≤ n-1`, otherwise
`K ← HMAC_K(V || 00)`, `V ← HMAC_K(V)` and retry. Returns `0` when the fuel is exhausted (`0` is never
an acceptable nonce). -/
def genLoopF (hm : List Byte → List Byte → List Byte) : Nat → List Byte → List Byte → Nat
  | 0, _, _ => 0
  | f+1, K, V =>
    select (inRange (bits2int (hm K V))) (bits2int (hm K V))
      (genLoopF hm f (hm K (hm K V ++ [⟨0⟩])) (hm (hm K (hm K V ++ [⟨0⟩])) (hm K V)))

def genLoop : Nat → List Byte → List Byte → Nat := genLoopF hmacSha256

/-- RFC 6979 §3.2 steps b–d: `K ← HMAC_K(V || 00 || int2octets(x) || bits2octets(h1))` with
`K = 00..00`, `V = 01..01`. -/
def drbgK1 (x : Nat) (h1 : List Byte) : List Byte :=
  hmacSha256 (replicateByte 32 0) (replicateByte 32 1 ++ [⟨0⟩] ++ int2octets x ++ bits2octets h1)
/-- Step e: `V ← HMAC_K(V)`. -/
def drbgV1 (x : Nat) (h1 : List Byte) : List Byte := hmacSha256 (drbgK1 x h1) (replicateByte 32 1)
/-- Step f: `K ← HMAC_K(V || 01 || int2octets(x) || bits2octets(h1))`. -/
def drbgK2 (x : Nat) (h1 : List Byte) : List Byte :=
  hmacSha256 (drbgK1 x h1) (drbgV1 x h1 ++ [⟨1⟩] ++ int2octets x ++ bits2octets h1)
/-- Step g: `V ← HMAC_K(V)`. -/
def drbgV2 (x : Nat) (h1 : List Byte) : List Byte := hmacSha256 (drbgK2 x h1) (drbgV1 x h1)

/-- RFC 6979 §3.2 steps b–h for private key `x` and message digest `h1` (32 octets). -/
def generateK (fuel : Nat) (x : Nat) (h1 : List Byte) : Nat := genLoop fuel (drbgK2 x h1) (drbgV2 x h1)

/-- The deterministic ECDSA nonce for message `m` under private key `x` (fuel 64). -/
def rfc6979K (x : Nat) (m : List Byte) : Nat := generateK 64 x (Sha.sha256 m)

/-! ## ECDSA (FIPS 186-5 §6.4.1 generation, §6.4.2 verification) -/

structure Sig where
  r : Nat
  s : Nat

instance : DecidableEq Sig := fun x y =>
  if h : x.r = y.r ∧ x.s = y.s then
    isTrue (by cases x; cases y; cases h with | intro h1 h2 => cases h1; cases h2; rfl)
  else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl⟩))

/-- `e = bits2int(SHA-256(m)) mod n` (FIPS 186-5 §6.4.1 step 2; `outlen = N = 256`). -/
def hashToInt (m : List Byte) : Nat := bits2int (Sha.sha256 m) % n

/-- Signature with the given nonce `k`: `r = (k·G).x mod n`, `s = k⁻¹(e + r·x) mod n`. The pair
`⟨0, 0⟩` marks the failures `k ∉ [1, n-1]`, `r = 0`, `s = 0` (RFC 6979 would draw a fresh nonce; the
probability is about `2^-255`); every verifier rejects it. -/
def ecdsaSignK (x k : Nat) (m : List Byte) : Sig :=
  match inRange k with
  | false => ⟨0, 0⟩
  | true =>
    let r := pointX (scalarMul k G) % n
    let s := (Fn.mul (Fn.inv ⟨k⟩) (Fn.add ⟨hashToInt m⟩ (Fn.mul ⟨r⟩ ⟨x⟩))).v
    match Nat.beq r 0 || Nat.beq s 0 with
    | true => ⟨0, 0⟩
    | false => ⟨r, s⟩

/-- Deterministic ECDSA (RFC 6979 nonce). -/
def ecdsaSign (x : Nat) (m : List Byte) : Sig := ecdsaSignK x (rfc6979K x m) m

/-- The arithmetic of FIPS 186-5 §6.4.2 after the range and key checks: `u₁ = e·s⁻¹`,
`u₂ = r·s⁻¹`, `R = u₁·G + u₂·Q`, accept iff `R ≠ O` and `R.x mod n = r`. -/
def verifyCore (Q : Point) (m : List Byte) (sig : Sig) : Bool :=
  let w := Fn.inv ⟨sig.s⟩
  let u1 := (hashToInt m * w.v) % n
  let u2 := (sig.r * w.v) % n
  match pointAdd (scalarMul u1 G) (scalarMul u2 Q) with
  | .inf => false
  | .aff rx _ => Nat.beq (rx.v % n) sig.r

/-- Public-key validation, then the core. -/
def verifyRS (Q : Point) (m : List Byte) (sig : Sig) : Bool :=
  match validPubKey Q with
  | false => false
  | true => verifyCore Q m sig

/-- `1 ≤ s ≤ n-1`, then the key check. -/
def verifyR (Q : Point) (m : List Byte) (sig : Sig) : Bool :=
  match inRange sig.s with
  | false => false
  | true => verifyRS Q m sig

/-- Full verification: `1 ≤ r ≤ n-1`, `1 ≤ s ≤ n-1`, public-key validation (not `O`, coordinates in
range, on the curve), `u₁ = e·s⁻¹`, `u₂ = r·s⁻¹`, `R = u₁·G + u₂·Q`, `R ≠ O` and `R.x mod n = r`. -/
def ecdsaVerify (Q : Point) (m : List Byte) (sig : Sig) : Bool :=
  match inRange sig.r with
  | false => false
  | true => verifyR Q m sig

/-- Low-s canonical form: `s ≤ (n-1)/2` (`n` is odd). -/
def isLowS (s : Nat) : Bool := Nat.ble s (n / 2)

/-- Nonce recovery from two signatures sharing `r`: `k = (e₁ - e₂)·(s₁ - s₂)⁻¹ mod n`. -/
def recoverNonce (s1 e1 s2 e2 : Nat) : Nat :=
  (Fn.mul (Fn.sub ⟨e1⟩ ⟨e2⟩) (Fn.inv (Fn.sub ⟨s1⟩ ⟨s2⟩))).v

/-- Private-key recovery from nonce reuse: `x = (s₁·k - e₁)·r⁻¹ mod n` with `k` as above. -/
def recoverPrivFromReuse (r s1 e1 s2 e2 : Nat) : Nat :=
  (Fn.mul (Fn.sub (Fn.mul ⟨s1⟩ ⟨recoverNonce s1 e1 s2 e2⟩) ⟨e1⟩) (Fn.inv ⟨r⟩)).v

end ECDSAP256
