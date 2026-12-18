-- SPDX-License-Identifier: Apache-2.0 OR MIT
import ECDSAP256TablesX
import ECDSAP256TablesA
/-!
# SHA-256 (NIST FIPS 180-4) — executable specification on own inductive types

Prelude only: no Mathlib, no Std, no byte-array type, no UInt32. Words and bytes are
own structures over `Nat`. Bitwise AND/XOR are byte-table lookups
(`ByteTables`) using only shift/mod/mul/add, because `Nat.land`/`Nat.xor`
carry a core logical postulate through `Nat.bitwise` and would fail the zero-postulate gate.
No pattern-match arm is a catch-all `_` over several constructors (those
import the same postulate via the matcher); every arm names its constructors.
-/

namespace ECDSAP256.Sha

/-- A byte: intended `v < 256` (`Byte.wf`). -/
structure Byte where
  v : Nat

/-- A 32-bit word: intended `v < 2^32` (`W32.wf`). -/
structure W32 where
  v : Nat

def Byte.wf (b : Byte) : Prop := b.v < 256
def W32.wf (w : W32) : Prop := w.v < 4294967296

instance : DecidableEq Byte := fun a b =>
  if h : a.v = b.v then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (congrArg Byte.v e))

instance : DecidableEq W32 := fun a b =>
  if h : a.v = b.v then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (congrArg W32.v e))

def M32 : Nat := 4294967296
def mask32 : Nat := 4294967295

/-- Byte XOR via table lookup: entry (a,b) at bit offset 8*(a*256+b). -/
def xorB (a b : Nat) : Nat := (ByteTables.TX >>> (8 * (a * 256 + b))) % 256
/-- Byte AND via table lookup. -/
def andB (a b : Nat) : Nat := (ByteTables.TA >>> (8 * (a * 256 + b))) % 256

def xor32n (a b : Nat) : Nat :=
  xorB (a % 256) (b % 256)
  + 256 * (xorB ((a >>> 8) % 256) ((b >>> 8) % 256)
  + 256 * (xorB ((a >>> 16) % 256) ((b >>> 16) % 256)
  + 256 * xorB ((a >>> 24) % 256) ((b >>> 24) % 256)))

def and32n (a b : Nat) : Nat :=
  andB (a % 256) (b % 256)
  + 256 * (andB ((a >>> 8) % 256) ((b >>> 8) % 256)
  + 256 * (andB ((a >>> 16) % 256) ((b >>> 16) % 256)
  + 256 * andB ((a >>> 24) % 256) ((b >>> 24) % 256)))

namespace W32
def xor (a b : W32) : W32 := ⟨xor32n a.v b.v⟩
def and (a b : W32) : W32 := ⟨and32n a.v b.v⟩
/-- Bitwise complement of a well-formed word. -/
def not (a : W32) : W32 := ⟨mask32 - a.v⟩
/-- Addition modulo 2^32 (FIPS 180-4 §3.2). -/
def add (a b : W32) : W32 := ⟨(a.v + b.v) % M32⟩
/-- Rotate right by `n` (0 < n < 32): the two parts are bit-disjoint for well-formed words. -/
def rotr (x : W32) (n : Nat) : W32 := ⟨(x.v >>> n) + ((x.v <<< (32 - n)) % M32)⟩
/-- Logical shift right. -/
def shr (x : W32) (n : Nat) : W32 := ⟨x.v >>> n⟩
def zero : W32 := ⟨0⟩
end W32

/-! ## FIPS 180-4 §4.1.2 functions -/
def Ch (x y z : W32) : W32 := W32.xor (W32.and x y) (W32.and (W32.not x) z)
def Maj (x y z : W32) : W32 := W32.xor (W32.xor (W32.and x y) (W32.and x z)) (W32.and y z)
def Sigma0 (x : W32) : W32 := W32.xor (W32.xor (W32.rotr x 2) (W32.rotr x 13)) (W32.rotr x 22)
def Sigma1 (x : W32) : W32 := W32.xor (W32.xor (W32.rotr x 6) (W32.rotr x 11)) (W32.rotr x 25)
def sigma0 (x : W32) : W32 := W32.xor (W32.xor (W32.rotr x 7) (W32.rotr x 18)) (W32.shr x 3)
def sigma1 (x : W32) : W32 := W32.xor (W32.xor (W32.rotr x 17) (W32.rotr x 19)) (W32.shr x 10)

/-- The eight working variables / hash state (FIPS 180-4 §6.2). -/
structure State where
  a : W32
  b : W32
  c : W32
  d : W32
  e : W32
  f : W32
  g : W32
  h : W32

instance : DecidableEq State := fun s t =>
  if h : s.a = t.a ∧ s.b = t.b ∧ s.c = t.c ∧ s.d = t.d ∧ s.e = t.e ∧ s.f = t.f ∧ s.g = t.g ∧ s.h = t.h then
    isTrue (by
      cases s; cases t
      cases h with | intro h1 h => cases h with | intro h2 h => cases h with | intro h3 h =>
      cases h with | intro h4 h => cases h with | intro h5 h => cases h with | intro h6 h =>
      cases h with | intro h7 h8 =>
      cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; rfl)
  else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

/-- A 512-bit message block as sixteen 32-bit words, big-endian order w0..w15. -/
structure Block where
  w0 : W32
  w1 : W32
  w2 : W32
  w3 : W32
  w4 : W32
  w5 : W32
  w6 : W32
  w7 : W32
  w8 : W32
  w9 : W32
  w10 : W32
  w11 : W32
  w12 : W32
  w13 : W32
  w14 : W32
  w15 : W32

/-- Round constants as words. -/
def mkWords : List Nat → List W32
  | [] => []
  | n :: ns => ⟨n⟩ :: mkWords ns

def K : List W32 := mkWords SHA256Consts.K256

def H0 : State :=
  ⟨⟨0x6a09e667⟩, ⟨0xbb67ae85⟩, ⟨0x3c6ef372⟩, ⟨0xa54ff53a⟩,
   ⟨0x510e527f⟩, ⟨0x9b05688c⟩, ⟨0x1f83d9ab⟩, ⟨0x5be0cd19⟩⟩

/-- `H0` agrees with the first-principles derivation in `SHA256Consts.H256`. -/
def H0words : List W32 := [H0.a, H0.b, H0.c, H0.d, H0.e, H0.f, H0.g, H0.h]

/-! ## Message schedule (FIPS 180-4 §6.2.2 step 1) -/
def nth : List W32 → Nat → W32
  | [], _ => W32.zero
  | x :: _, 0 => x
  | _ :: xs, i+1 => nth xs i

/-- Expand the schedule, kept reversed (head = most recent word). -/
def expandRev (rev : List W32) : Nat → List W32
  | 0 => rev
  | n+1 => expandRev (W32.add (W32.add (sigma1 (nth rev 1)) (nth rev 6))
                               (W32.add (sigma0 (nth rev 14)) (nth rev 15)) :: rev) n

def blockWordsRev (b : Block) : List W32 :=
  [b.w15, b.w14, b.w13, b.w12, b.w11, b.w10, b.w9, b.w8, b.w7, b.w6, b.w5, b.w4, b.w3, b.w2, b.w1, b.w0]

/-- The 64-word schedule W0..W63. -/
def schedule (b : Block) : List W32 := (expandRev (blockWordsRev b) 48).reverse

/-! ## Compression (FIPS 180-4 §6.2.2 steps 2-4) -/
def round (s : State) (k w : W32) : State :=
  let T1 := W32.add (W32.add (W32.add (W32.add s.h (Sigma1 s.e)) (Ch s.e s.f s.g)) k) w
  let T2 := W32.add (Sigma0 s.a) (Maj s.a s.b s.c)
  ⟨W32.add T1 T2, s.a, s.b, s.c, W32.add s.d T1, s.e, s.f, s.g⟩

def rounds : State → List W32 → List W32 → State
  | s, k :: ks, w :: ws => rounds (round s k w) ks ws
  | s, [], _ => s
  | s, _ :: _, [] => s

def addState (h s : State) : State :=
  ⟨W32.add h.a s.a, W32.add h.b s.b, W32.add h.c s.c, W32.add h.d s.d,
   W32.add h.e s.e, W32.add h.f s.f, W32.add h.g s.g, W32.add h.h s.h⟩

/-- One compression: `H(i) = compress H(i-1) M(i)`. -/
def compress (h : State) (b : Block) : State := addState h (rounds h K (schedule b))

/-- Left fold of a block-step function over a block list. The step is a parameter so that the
one-step unfolding lemma `foldBlocks_cons` is checked by the kernel with an opaque step: a direct
recursion through `compress` makes the kernel's definitional check unfold the compression on a
symbolic state, which does not terminate in practice. -/
def foldBlocks (f : State → Block → State) : List Block → State → State
  | [], s => s
  | b :: bs, s => foldBlocks f bs (f s b)

/-- Merkle–Damgård chaining of `compress` over the message blocks. -/
def hashBlocks (bs : List Block) (s : State) : State := foldBlocks compress bs s

/-! ## Padding and parsing (FIPS 180-4 §5.1.1, §5.2.1) -/
def zeros : Nat → List Byte
  | 0 => []
  | n+1 => ⟨0⟩ :: zeros n

/-- 64-bit big-endian length field. -/
def be64 (n : Nat) : List Byte :=
  [⟨(n >>> 56) % 256⟩, ⟨(n >>> 48) % 256⟩, ⟨(n >>> 40) % 256⟩, ⟨(n >>> 32) % 256⟩,
   ⟨(n >>> 24) % 256⟩, ⟨(n >>> 16) % 256⟩, ⟨(n >>> 8) % 256⟩, ⟨n % 256⟩]

/-- Number of zero bytes after the 0x80 byte so that the padded length is a multiple of 64. -/
def padZeroCount (len : Nat) : Nat := (119 - len % 64) % 64

def padMessage (m : List Byte) : List Byte :=
  m ++ (⟨0x80⟩ :: zeros (padZeroCount m.length)) ++ be64 (8 * m.length)

/-- Four big-endian bytes to a word; short inputs yield zero and the empty remainder. -/
def word4 : List Byte → W32 × List Byte
  | b0 :: b1 :: b2 :: b3 :: rest => (⟨b0.v * 16777216 + b1.v * 65536 + b2.v * 256 + b3.v⟩, rest)
  | [] => (W32.zero, [])
  | [_] => (W32.zero, [])
  | [_, _] => (W32.zero, [])
  | [_, _, _] => (W32.zero, [])

def toBlock (l : List Byte) : Block :=
  let p0 := word4 l
  let p1 := word4 p0.2
  let p2 := word4 p1.2
  let p3 := word4 p2.2
  let p4 := word4 p3.2
  let p5 := word4 p4.2
  let p6 := word4 p5.2
  let p7 := word4 p6.2
  let p8 := word4 p7.2
  let p9 := word4 p8.2
  let p10 := word4 p9.2
  let p11 := word4 p10.2
  let p12 := word4 p11.2
  let p13 := word4 p12.2
  let p14 := word4 p13.2
  let p15 := word4 p14.2
  ⟨p0.1, p1.1, p2.1, p3.1, p4.1, p5.1, p6.1, p7.1, p8.1, p9.1, p10.1, p11.1, p12.1, p13.1, p14.1, p15.1⟩

def takeN : Nat → List Byte → List Byte
  | 0, _ => []
  | _+1, [] => []
  | n+1, x :: xs => x :: takeN n xs

def dropN : Nat → List Byte → List Byte
  | 0, l => l
  | _+1, [] => []
  | n+1, _ :: xs => dropN n xs

/-- Split a padded message into 64-byte blocks; `fuel` bounds the recursion. -/
def blocksAux : Nat → List Byte → List Block
  | 0, _ => []
  | _+1, [] => []
  | n+1, b :: bs => toBlock (takeN 64 (b :: bs)) :: blocksAux n (dropN 64 (b :: bs))

def blocks (l : List Byte) : List Block := blocksAux (l.length / 64 + 1) l

/-! ## Digest serialization -/
def w32ToBytes (w : W32) : List Byte :=
  [⟨(w.v >>> 24) % 256⟩, ⟨(w.v >>> 16) % 256⟩, ⟨(w.v >>> 8) % 256⟩, ⟨w.v % 256⟩]

def stateToBytes (s : State) : List Byte :=
  w32ToBytes s.a ++ w32ToBytes s.b ++ w32ToBytes s.c ++ w32ToBytes s.d ++
  w32ToBytes s.e ++ w32ToBytes s.f ++ w32ToBytes s.g ++ w32ToBytes s.h

/-- SHA-256 of a byte message (FIPS 180-4 §6.2). -/
def sha256 (m : List Byte) : List Byte := stateToBytes (hashBlocks (blocks (padMessage m)) H0)

/-- Bytes from a list of naturals (display/test helper; well-formed iff each < 256). -/
def bytesOf : List Nat → List Byte
  | [] => []
  | n :: ns => ⟨n⟩ :: bytesOf ns

end ECDSAP256.Sha
