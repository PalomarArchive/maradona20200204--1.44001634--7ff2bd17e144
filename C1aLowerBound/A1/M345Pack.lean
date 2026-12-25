/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345Fast

/-!
# Packed 40-Bit `Nat`-Chunk Stream Decoder for `M345 V4` (`M345Pack`)

Packs an entire `M345Cert` (or split part) into a flat `List Nat` of 36×40-bit chunks:
- PSD factor entries (`max ~ 2e11 < 2^38 < 2^39`): 1×40-bit word (`readI40`, 10 hex chars)
- Linear/SOC/free weights (`max ~ 5e18 < 2^63 < 2^79`): 2×40-bit words (`readN80`/`readI80`)
- `Acc` coefficients (`max ~ 10^{31} < 2^{110} < 2^{119}`): 3×40-bit words (`readI120`)
- Direct 160-bit `unpackAcc160` packs 9×`(key40, val120)` pairs per chunk into depth-10 `Trie`!
-/

@[expose] public section

namespace C1aLower.A1.M345

def B20  : Nat := 0x100000
def B40W : Nat := 0x10000000000
def H40  : Nat := 0x8000000000
def B80  : Nat := 0x100000000000000000000
def H80  : Nat := 0x80000000000000000000
def B120 : Nat := 0x1000000000000000000000000000000
def H120 : Nat := 0x800000000000000000000000000000
def CHUNK_WORDS : Nat := 139

structure Cur where
  cur  : Nat
  rem  : Nat
  rest : List Nat

def readW : Cur → Nat × Cur
  | ⟨_, 0, []⟩ => (0, ⟨0, 0, []⟩)
  | ⟨_, 0, x :: xs⟩ => (x % B40W, ⟨x / B40W, CHUNK_WORDS - 1, xs⟩)
  | ⟨cur, r + 1, xs⟩ => (cur % B40W, ⟨cur / B40W, r, xs⟩)

def readI40 (c : Cur) : Int × Cur :=
  let (w, c) := readW c
  ((w : Int) - (H40 : Int), c)

def readN80 (c : Cur) : Nat × Cur :=
  let (w0, c) := readW c
  let (w1, c) := readW c
  (w0 + w1 * B40W, c)

def readI80 (c : Cur) : Int × Cur :=
  let (raw, c) := readN80 c
  ((raw : Int) - (H80 : Int), c)

def readList {α : Type} (f : Cur → α × Cur) : Nat → Cur → List α → List α × Cur
  | 0, c, acc => (acc.reverse, c)
  | n + 1, c, acc => let (x, c) := f c; readList f n c (x :: acc)

def readVec40N (n : Nat) (c : Cur) : List Int × Cur :=
  readList readI40 n c []

def unpackChunk160 : Nat → Nat → Trie → Trie
  | 0, _, t => t
  | k + 1, x, t =>
      let key := x % B40W
      let x1 := x / B40W
      let v : Int := ((x1 % B120 : Nat) : Int) - (H120 : Int)
      let t' := if v == 0 then t else Trie.add 10 (key % 1048576) v t
      unpackChunk160 k (x1 / B120) t'

def unpackAcc160List : List Nat → Nat → List Trie → List Trie
  | [], _, acc => acc
  | x :: xs, n, acc =>
      if n == 0 then acc
      else if n ≤ 18 then unpackChunk160 n x .empty :: acc
      else unpackAcc160List xs (n - 18) (unpackChunk160 18 x .empty :: acc)

def mergeTriePair : List Trie → List Trie
  | a :: b :: rest => Trie.merge 10 a b :: mergeTriePair rest
  | xs => xs

def mergeTrieAll : Nat → List Trie → Trie
  | _, [] => .empty
  | _, [t] => t
  | 0, t :: ts => ts.foldl (Trie.merge 10) t
  | f + 1, ts => mergeTrieAll f (mergeTriePair ts)

/-- Direct 160-bit chunk decoder for `neg` accumulators (tree-merged sorted 18-entry chunks -> O(log N) WHNF depth!). -/
def unpackAcc160 : List Nat → Acc
  | [] => (.empty, 0)
  | hdr :: body =>
      let c0 : Int := ((hdr % B120 : Nat) : Int) - (H120 : Int)
      let n := (hdr / B120) % B40W
      (mergeTrieAll 12 (unpackAcc160List body n []), c0)

def unpackPairsChunk160 : Nat → Nat → List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | 0, _, acc => acc
  | k + 1, x, acc =>
      let key := x % B20
      let x1 := x / B20
      let dfs := x1 % B20
      let x2 := x1 / B20
      let v : Int := ((x2 % B120 : Nat) : Int) - (H120 : Int)
      unpackPairsChunk160 k (x2 / B120) ((dfs, key, v) :: acc)

def unpackPairsList160 : List Nat → Nat → List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | [], _, acc => acc
  | x :: xs, n, acc =>
      if n == 0 then acc
      else if n ≤ 18 then unpackPairsChunk160 n x acc
      else unpackPairsList160 xs (n - 18) (unpackPairsChunk160 18 x acc)

/-- Zero-`Trie.add` 160-bit decoder for `neg` pair-streams (`O(N)` tail-recursive, DFS-ordered!). -/
def unpackPairs160 : List Nat → PairsAcc
  | [] => ([], 0)
  | hdr :: body =>
      let c0 : Int := ((hdr % B120 : Nat) : Int) - (H120 : Int)
      let n := (hdr / B120) % B40W
      (unpackPairsList160 body n [], c0)

/-- Zero-`Trie.add` 16-bucket 160-bit decoder (max bucket ≤ 800, zero `deep recursion`!). -/
def unpackBuckets160 (raw : Int × List (Nat × List Nat)) : BucketsAcc :=
  (raw.2.map (fun (n, cs) => unpackPairsList160 cs n []), raw.1)

def readScalar (c : Cur) : ScalarTerm × Cur :=
  let (tag, c) := readW c
  let (a, c) := readW c
  let (b, c) := readW c
  let (d, c) := readW c
  let (w, c) := readN80 c
  let sc :=
    if tag == 0 then .constHalf w
    else if tag == 1 then .b1 w
    else if tag == 2 then .a1u1 w
    else if tag == 3 then .b1z1 w
    else if tag == 4 then .uz1 a w
    else if tag == 5 then .vk a w
    else if tag == 6 then .v2z a b w
    else if tag == 7 then .v2u a b w
    else if tag == 8 then .uzwNN a b d w
    else if tag == 9 then .parseval a w
    else if tag == 10 then .parsevalZ a b w
    else .parsevalU a b w
  (sc, c)

def readWPoly (c : Cur) : WPoly × Cur :=
  let (tag, c) := readW c
  let (r, c) := readW c
  let wp :=
    if tag == 0 then .one
    else if tag == 1 then .boxLo r
    else if tag == 2 then .boxHi r
    else .boxQ r
  (wp, c)

def unpackCert (chunks : List Nat) : M345Cert :=
  let c : Cur := ⟨0, 0, chunks⟩
  let (n0, c) := readW c
  let (zeroParseval, c) := readList (fun c => let (k, c) := readW c; let (w, c) := readI80 c; ((k, w), c)) n0 c []
  let readSoc := fun c =>
    let (k, c) := readW c; let (al, c) := readI80 c; let (be, c) := readI80 c; let (ga, c) := readI80 c
    ((k, al, be, ga), c)
  let readSocRK := fun c =>
    let (r, c) := readW c; let (k, c) := readW c
    let (al, c) := readI80 c; let (be, c) := readI80 c; let (ga, c) := readI80 c
    ((r, k, al, be, ga), c)
  let (n2, c) := readW c; let (soc3, c) := readList readSoc n2 c []
  let (n3, c) := readW c; let (soc3Z, c) := readList readSocRK n3 c []
  let (n4, c) := readW c; let (soc3U, c) := readList readSocRK n4 c []
  let (n5, c) := readW c
  let (wToep, c) := readList (fun c =>
    let (blk, c) := readW c; let (wp, c) := readWPoly c
    let (nv, c) := readW c; let (len, c) := readW c
    let (vs, c) := readList (fun c => let (r, c) := readVec40N len c; let (i, c) := readVec40N len c; ((r, i), c)) nv c []
    ((blk, wp, vs), c)) n5 c []
  let (n6, c) := readW c
  let (matToep, c) := readList (fun c =>
    let (blk, c) := readW c; let (m, c) := readW c
    let (basis, c) := readList readW m c []
    let (nf, c) := readW c; let (len, c) := readW c
    let (facs, c) := readList (fun c =>
      readList (fun c => let (r, c) := readVec40N len c; let (i, c) := readVec40N len c; ((r, i), c)) m c []) nf c []
    ((blk, basis, facs), c)) n6 c []
  let (n7, c) := readW c
  let (gramCols, c) := readList (fun c =>
    let (d, c) := readW c; let (rk, c) := readW c
    readList (fun c => let (f1, c) := readW c; let (f2, c) := readW c; let (v, c) := readVec40N rk c; ((f1, f2, v), c)) d c []) n7 c []
  let (n7w, c) := readW c
  let (wGramCols, c) := readList (fun c =>
    let (wp, c) := readWPoly c; let (d, c) := readW c; let (rk, c) := readW c
    let (cols, c) := readList (fun c => let (f, c) := readW c; let (v, c) := readVec40N rk c; ((f, v), c)) d c []
    ((wp, cols), c)) n7w c []
  let (hasCab, c) := readW c
  let (cabCols, c) :=
    if hasCab == 0 then (none, c)
    else
      let (kc, c) := readW c; let (rk, c) := readW c
      let (ca, c) := readList (readVec40N rk) kc c []
      let (cb, c) := readList (readVec40N rk) kc c []
      (some (ca, cb), c)
  let (n8, c) := readW c
  let (matPSchur, c) := readList (fun c =>
    let (k, c) := readW c; let (nb, c) := readW c; let (rk, c) := readW c
    let (cols, c) := readList (fun c =>
      let (fp, c) := readW c; let (cp, c) := readVec40N rk c; let (dp, c) := readVec40N rk c
      ((fp, cp, dp), c)) nb c []
    ((k, cols), c)) n8 c []
  let (hasPB, c) := readW c
  let (matPBound, c) :=
    if hasPB == 0 then (none, c)
    else
      let (K, c) := readW c; let (nb, c) := readW c; let (rk, c) := readW c
      let (cols, c) := readList (fun c =>
        let (fp, c) := readW c; let (cp, c) := readVec40N rk c; ((fp, cp), c)) nb c []
      (some (K, cols), c)
  let (n1, c) := readW c
  let (scalars, _) := readList readScalar n1 c []
  { zeroParseval, scalars, soc3, soc3Z, soc3U, wToep, matToep, gramCols, wGramCols, cabCols, matPSchur, matPBound }

end C1aLower.A1.M345
