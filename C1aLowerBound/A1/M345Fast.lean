/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345Run

/-!
# Fast SWAR Kernel Verifier & Split-Leaf `checkPartEq` for `Master3Body V2` (`M345Fast`)

Zero Mathlib, zero `Array` indexing:
1. Balanced `mergeAccs` (`O(log N)` trie merge depth)
2. Kronecker-substitution SWAR `Nat.mul` (`B96 = 2^96` lanes) for 1D `autocorr`, `crosscorr`,
   AND padded-1D 2D Toeplitz (`2D_R`, `Q_f`, `Q_nu`) in a single sequential pass!
3. Split-leaf `checkPartEq` (`st + neg == 0`) so heavy leaves stay under 1-2 GB RAM on Palomar CI!
-/

@[expose] public section

namespace C1aLower.A1.M345

def mergePairwise : List Acc → List Acc
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeAcc x y :: mergePairwise rest

def mergeAccLoop : Nat → List Acc → Acc
  | _, [] => (.empty, 0)
  | _, [x] => x
  | 0, x :: xs => xs.foldl mergeAcc x
  | fuel + 1, xs => mergeAccLoop fuel (mergePairwise xs)

def mergeAccs (xs : List Acc) : Acc := mergeAccLoop 16 xs

def Trie.isZero : Trie → Bool
  | .empty => true
  | .leaf _ v => v == 0
  | .node c0 c1 c2 c3 => c0.isZero && c1.isZero && c2.isZero && c3.isZero

def B40 : Nat := 0x10000000000
def B96 : Nat := 0x1000000000000000000000000

def splitSignPackGo : List Int → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | [], _, pf, nf, pr, nr => (pf, nf, pr, nr)
  | x :: rest, sh, pf, nf, pr, nr =>
      match x with
      | Int.ofNat n => splitSignPackGo rest (sh * B96) (pf + n * sh) nf (pr * B96 + n) (nr * B96)
      | Int.negSucc m =>
          let n := m + 1
          splitSignPackGo rest (sh * B96) pf (nf + n * sh) (pr * B96) (nr * B96 + n)

def splitSignPack (xs : List Int) : Nat × Nat × Nat × Nat :=
  splitSignPackGo xs 1 0 0 0 0

def vecBounded (xs : List Int) : Bool :=
  xs.all (fun x => x.natAbs < B40)

def unpackSwarPairsGo : Nat → Nat → Nat → Nat → Nat → List (Int × Int) → List (Int × Int)
  | 0, _, _, _, _, acc => acc
  | k + 1, pr, nr, pi, ni, acc =>
      let rv : Int := ((pr % B96 : Nat) : Int) - ((nr % B96 : Nat) : Int)
      let iv : Int := ((pi % B96 : Nat) : Int) - ((ni % B96 : Nat) : Int)
      unpackSwarPairsGo k (pr / B96) (nr / B96) (pi / B96) (ni / B96) ((rv, iv) :: acc)

def unpackSwarPairs (n : Nat) (pRe nRe pIm nIm : Nat) : List (Int × Int) :=
  unpackSwarPairsGo n pRe nRe pIm nIm []

def sumAutocorrSWAR (n : Nat) (vecs : List (List Int × List Int)) : List (Int × Int) :=
  let (pRe, nRe, pIm, nIm) := vecs.foldl (fun (pRe, nRe, pIm, nIm) (rv, iv) =>
    let (rpf, rnf, rpr, rnr) := splitSignPack rv
    let (ipf, inf, ipr, inr) := splitSignPack iv
    (pRe + rpf * rpr + rnf * rnr + ipf * ipr + inf * inr,
     nRe + rpf * rnr + rnf * rpr + ipf * inr + inf * ipr,
     pIm + rpf * ipr + rnf * inr + ipf * rnr + inf * rpr,
     nIm + rpf * inr + rnf * ipr + ipf * rpr + inf * rnr)) (0, 0, 0, 0)
  unpackSwarPairs n pRe nRe pIm nIm

abbrev PackedCplx := (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)

def sumAutocorrPacked (n : Nat) (vecs : List PackedCplx) : List (Int × Int) :=
  let (pRe, nRe, pIm, nIm) := vecs.foldl (fun (pRe, nRe, pIm, nIm) ((rpf, rnf, rpr, rnr), (ipf, inf, ipr, inr)) =>
    (pRe + rpf * rpr + rnf * rnr + ipf * ipr + inf * inr,
     nRe + rpf * rnr + rnf * rpr + ipf * inr + inf * ipr,
     pIm + rpf * ipr + rnf * inr + ipf * rnr + inf * rpr,
     nIm + rpf * inr + rnf * ipr + ipf * rpr + inf * rnr)) (0, 0, 0, 0)
  unpackSwarPairs n pRe nRe pIm nIm

def sumCrosscorrPacked (n : Nat) (vp vq : List PackedCplx) : List (Int × Int) :=
  let rec go : List PackedCplx → List PackedCplx → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
    | ((prp, prn, prpr, prnr), (pip, pin, pipr, pinr)) :: xs,
      ((qrp, qrn, qrpr, qrnr), (qip, qin, qipr, qinr)) :: ys, c1, c2, c3, c4 =>
        go xs ys
          (c1 + prp * qrpr + prn * qrnr + qrp * prpr + qrn * prnr + pip * qipr + pin * qinr + qip * pipr + qin * pinr)
          (c2 + prp * qrnr + prn * qrpr + qrp * prnr + qrn * prpr + pip * qinr + pin * qipr + qip * pinr + qin * pipr)
          (c3 + prp * qipr + prn * qinr + qrp * pipr + qrn * pinr + pip * qrnr + pin * qrpr + qip * prnr + qin * prpr)
          (c4 + prp * qinr + prn * qipr + qrp * pinr + qrn * pipr + pip * qrpr + pin * qrnr + qip * prpr + qin * prnr)
    | _, _, c1, c2, c3, c4 => (c1, c2, c3, c4)
  let (c1, c2, c3, c4) := go vp vq 0 0 0 0
  unpackSwarPairs n c1 c2 c3 c4

def sumCrosscorrSWAR (n : Nat) (pairs : List (List Int × List Int × List Int × List Int)) :
    List (Int × Int) :=
  let (c1, c2, c3, c4) := pairs.foldl (fun (c1, c2, c3, c4) (pR, pI, qR, qI) =>
    let (prp, prn, prpr, prnr) := splitSignPack pR
    let (pip, pin, pipr, pinr) := splitSignPack pI
    let (qrp, qrn, qrpr, qrnr) := splitSignPack qR
    let (qip, qin, qipr, qinr) := splitSignPack qI
    (c1 + prp * qrpr + prn * qrnr + qrp * prpr + qrn * prnr + pip * qipr + pin * qinr + qip * pipr + qin * pinr,
     c2 + prp * qrnr + prn * qrpr + qrp * prnr + qrn * prpr + pip * qinr + pin * qipr + qip * pinr + qin * pipr,
     c3 + prp * qipr + prn * qinr + qrp * pipr + qrn * pinr + pip * qrnr + pin * qrpr + qip * prnr + qin * prpr,
     c4 + prp * qinr + prn * qipr + qrp * pinr + qrn * pipr + pip * qrpr + pin * qrnr + qip * prpr + qin * prnr))
    (0, 0, 0, 0)
  unpackSwarPairs n c1 c2 c3 c4

def zipPairLists : List (List Int × List Int) → List (List Int × List Int) →
    List (List Int × List Int × List Int × List Int)
  | (r1, i1) :: xs, (r2, i2) :: ys => (r1, i1, r2, i2) :: zipPairLists xs ys
  | _, _ => []

def transposeModeCons : List (List Int × List Int) → List (List (List Int × List Int)) →
    List (List (List Int × List Int))
  | x :: xs, c :: cs => (x :: c) :: transposeModeCons xs cs
  | _, _ => []

def transposeModes (m : Nat) : List (List (List Int × List Int)) → List (List (List Int × List Int))
  | [] => List.replicate m []
  | fac :: rest => transposeModeCons fac (transposeModes m rest)

def emitMatToepFastInner (blk n bp : Nat) (vp : List (List Int × List Int)) (mult : Int) :
    List (Nat × List (List Int × List Int)) → Acc → Acc
  | [], st => st
  | (bq, vq) :: rest, st =>
      let qs := sumCrosscorrSWAR n (zipPairLists vp vq)
      let st := emitToepWeighted st blk qs [(bp, bq, 1)] mult
      emitMatToepFastInner blk n bp vp mult rest st

def emitMatToepFastLoop (blk n : Nat) (mult : Int) :
    List (Nat × List (List Int × List Int)) → Acc → Acc
  | [], st => st
  | (bp, vp) :: rest, st =>
      let qs := sumAutocorrSWAR n vp
      let st := emitToepWeighted st blk qs [(bp, bp, 1)] mult
      let st := emitMatToepFastInner blk n bp vp mult rest st
      emitMatToepFastLoop blk n mult rest st

def mapMergeGo {α : Type} (f : α → Option Acc) : List α → List Acc → Option Acc
  | [], accs => some (mergeAccs accs)
  | x :: xs, accs => match f x with
      | none => none
      | some a => mapMergeGo f xs (a :: accs)

def mapMerge {α : Type} (f : α → Option Acc) (xs : List α) : Option Acc :=
  mapMergeGo f xs []

/-! ### SWAR `dotSWAR` for Real Gram, `C_ab`, `matP_schur`, `matP_bound` -/

abbrev PackedCol := Nat × Nat × Nat × Nat

@[inline] def dotSWAR (shift : Nat) (c1 c2 : PackedCol) : Int :=
  let pos := ((c1.1 * c2.2.2.1 + c1.2.1 * c2.2.2.2) / shift) % B96
  let neg := ((c1.1 * c2.2.2.2 + c1.2.1 * c2.2.2.1) / shift) % B96
  (pos : Int) - (neg : Int)

def emitGramInnerSWAR (shift : Nat) (fi1 fi2 : Nat) (ci : PackedCol) (mult : Int) :
    List (Nat × Nat × PackedCol) → Acc → Acc
  | [], st => st
  | (fj1, fj2, cj) :: rest, st =>
      let g := dotSWAR shift ci cj
      let st := if g == 0 then st else addMono st fi1 fi2 fj1 fj2 (2 * mult * g)
      emitGramInnerSWAR shift fi1 fi2 ci mult rest st

def emitGramColsSWARLoop (shift : Nat) (mult : Int) : List (Nat × Nat × PackedCol) → Acc → Acc
  | [], st => st
  | (fi1, fi2, ci) :: rest, st =>
      let g := dotSWAR shift ci ci
      let st := if g == 0 then st else addMono st fi1 fi2 fi1 fi2 (mult * g)
      let st := emitGramInnerSWAR shift fi1 fi2 ci mult rest st
      emitGramColsSWARLoop shift mult rest st

def emitGramColsSWARRows (shift : Nat) (mult : Int) :
    List (Nat × Nat × PackedCol) → List Acc → List Acc
  | [], accs => accs
  | (fi1, fi2, ci) :: rest, accs =>
      let g := dotSWAR shift ci ci
      let row := if g == 0 then (.empty, 0) else addMono (.empty, 0) fi1 fi2 fi1 fi2 (mult * g)
      let row := emitGramInnerSWAR shift fi1 fi2 ci mult rest row
      emitGramColsSWARRows shift mult rest (row :: accs)

def emitGramColsSWAR (rk : Nat) (mult : Int) (cols : List (Nat × Nat × List Int)) (st : Acc) : Acc :=
  let shift := B96 ^ (rk - 1)
  let pcols := cols.map (fun (f1, f2, v) => (f1, f2, splitSignPack v))
  if cols.length > 12 then
    mergeAcc st (mergeAccs (emitGramColsSWARRows shift mult pcols []))
  else
    emitGramColsSWARLoop shift mult pcols st

def emitWGramInnerSWAR (shift : Nat) (wTerms : List (Nat × Nat × Int)) (fi : Nat) (ci : PackedCol) (mult : Int) :
    List (Nat × PackedCol) → Acc → Acc
  | [], st => st
  | (fj, cj) :: rest, st =>
      let g := dotSWAR shift ci cj
      let st := if g == 0 then st else addMonoTerms st fi fj (2 * mult * g) wTerms
      emitWGramInnerSWAR shift wTerms fi ci mult rest st

def emitWGramColsSWARLoop (shift : Nat) (wTerms : List (Nat × Nat × Int)) (mult : Int) :
    List (Nat × PackedCol) → Acc → Acc
  | [], st => st
  | (fi, ci) :: rest, st =>
      let g := dotSWAR shift ci ci
      let st := if g == 0 then st else addMonoTerms st fi fi (mult * g) wTerms
      let st := emitWGramInnerSWAR shift wTerms fi ci mult rest st
      emitWGramColsSWARLoop shift wTerms mult rest st

def emitWGramColsSWAR (rk : Nat) (wTerms : List (Nat × Nat × Int)) (mult : Int)
    (cols : List (Nat × List Int)) (st : Acc) : Acc :=
  let shift := B96 ^ (rk - 1)
  let pcols := cols.map (fun (f, v) => (f, splitSignPack v))
  emitWGramColsSWARLoop shift wTerms mult pcols st

def emitCabCCSWAR (shift m : Nat) (cm : PackedCol) (mult : Int) : Nat → List PackedCol → Acc → Acc
  | _, [], st => st
  | n, cn :: rest, st =>
      let g := dotSWAR shift cm cn
      let st := if g == 0 then st else
        let s := 2 * mult * g
        let st := addMono st 0 0 0 (fc false (n - m)) s
        let st := addMono st 0 0 0 (fc false (m + n)) s
        addMono st 0 0 (fc false m) (fc false n) (-2 * s)
      emitCabCCSWAR shift m cm mult (n + 1) rest st

def emitCabSSSWAR (shift m : Nat) (cm : PackedCol) (mult : Int) : Nat → List PackedCol → Acc → Acc
  | _, [], st => st
  | n, cn :: rest, st =>
      let g := dotSWAR shift cm cn
      let st := if g == 0 then st else
        let s := 2 * mult * g
        let st := addMono st 0 0 0 (fc false (n - m)) s
        let st := addMono st 0 0 0 (fc false (m + n)) (-s)
        addMono st 0 0 (fc true m) (fc true n) (-2 * s)
      emitCabSSSWAR shift m cm mult (n + 1) rest st

def emitCabCSSWAR (shift m : Nat) (cm : PackedCol) (mult : Int) : Nat → List PackedCol → Acc → Acc
  | _, [], st => st
  | n, cn :: rest, st =>
      let g := dotSWAR shift cm cn
      let st := if g == 0 then st else
        let s := 2 * mult * g
        let st := addMono st 0 0 0 (fc true (m + n)) s
        let st := addMono st 0 0 (fc false m) (fc true n) (-2 * s)
        if n > m then addMono st 0 0 0 (fc true (n - m)) s
        else if n < m then addMono st 0 0 0 (fc true (m - n)) (-s)
        else st
      emitCabCSSWAR shift m cm mult (n + 1) rest st

def emitCabALoopSWAR (shift : Nat) (colsB : List PackedCol) (mult : Int) : Nat → List PackedCol → Acc → Acc
  | _, [], st => st
  | m, cm :: rest, st =>
      let g := dotSWAR shift cm cm
      let st := if g == 0 then st else
        let s := mult * g
        let st := addConst st s
        let st := addMono st 0 0 0 (fc false (2 * m)) s
        addMono st 0 0 (fc false m) (fc false m) (-2 * s)
      let st := emitCabCCSWAR shift m cm mult (m + 1) rest st
      let st := emitCabCSSWAR shift m cm mult 1 colsB st
      emitCabALoopSWAR shift colsB mult (m + 1) rest st

def emitCabBLoopSWAR (shift : Nat) (mult : Int) : Nat → List PackedCol → Acc → Acc
  | _, [], st => st
  | m, cm :: rest, st =>
      let g := dotSWAR shift cm cm
      let st := if g == 0 then st else
        let s := mult * g
        let st := addConst st s
        let st := addMono st 0 0 0 (fc false (2 * m)) (-s)
        addMono st 0 0 (fc true m) (fc true m) (-2 * s)
      let st := emitCabSSSWAR shift m cm mult (m + 1) rest st
      emitCabBLoopSWAR shift mult (m + 1) rest st

def emitCabColsSWAR (rk : Nat) (mult : Int) (colsA colsB : List (List Int)) (st : Acc) : Acc :=
  let shift := B96 ^ (rk - 1)
  let pA := colsA.map splitSignPack
  let pB := colsB.map splitSignPack
  let st := emitCabALoopSWAR shift pB mult 1 pA st
  emitCabBLoopSWAR shift mult 1 pB st

def emitMatPSchurInnerSWAR (shift k fp : Nat) (cp dp : PackedCol) (mult : Int) :
    List (Nat × PackedCol × PackedCol) → Acc → Acc
  | [], st => st
  | (fq, cq, dq) :: rest, st =>
      let gcc := dotSWAR shift cp cq
      let gdd := dotSWAR shift dp dq
      let gcd := dotSWAR shift cp dq + dotSWAR shift cq dp
      let st := if gcc == 0 then st else addMono st 0 0 fp fq (2 * mult * gcc)
      let st := if gdd == 0 then st else addVMono st k fp fq (2 * mult * gdd)
      let st := if gcd == 0 then st else
        let ak := fc false k; let bk := fc true k
        let st := addMono st ak ak fp fq (2 * mult * gcd)
        addMono st bk bk fp fq (2 * mult * gcd)
      emitMatPSchurInnerSWAR shift k fp cp dp mult rest st

def emitMatPSchurColsSWARLoop (shift k : Nat) (mult : Int) : List (Nat × PackedCol × PackedCol) → Acc → Acc
  | [], st => st
  | (fp, cp, dp) :: rest, st =>
      let gcc := dotSWAR shift cp cp
      let gdd := dotSWAR shift dp dp
      let gcd := dotSWAR shift cp dp
      let st := if gcc == 0 then st else addMono st 0 0 fp fp (mult * gcc)
      let st := if gdd == 0 then st else addVMono st k fp fp (mult * gdd)
      let st := if gcd == 0 then st else
        let ak := fc false k; let bk := fc true k
        let st := addMono st ak ak fp fp (2 * mult * gcd)
        addMono st bk bk fp fp (2 * mult * gcd)
      let st := emitMatPSchurInnerSWAR shift k fp cp dp mult rest st
      emitMatPSchurColsSWARLoop shift k mult rest st

def emitMatPSchurColsSWAR (rk k : Nat) (mult : Int) (cols : List (Nat × List Int × List Int)) (st : Acc) : Acc :=
  let shift := B96 ^ (rk - 1)
  let pcols := cols.map (fun (fp, cp, dp) => (fp, splitSignPack cp, splitSignPack dp))
  emitMatPSchurColsSWARLoop shift k mult pcols st

def emitMatPBoundInnerSWAR (shift K fp : Nat) (cp : PackedCol) (mult : Int) :
    List (Nat × PackedCol) → Acc → Acc
  | [], st => st
  | (fq, cq) :: rest, st =>
      let g := dotSWAR shift cp cq
      let st := if g == 0 then st else addMatPBoundPair K fp fq (2 * mult * g) st
      emitMatPBoundInnerSWAR shift K fp cp mult rest st

def emitMatPBoundColsSWARLoop (shift K : Nat) (mult : Int) : List (Nat × PackedCol) → Acc → Acc
  | [], st => st
  | (fp, cp) :: rest, st =>
      let g := dotSWAR shift cp cp
      let st := if g == 0 then st else addMatPBoundPair K fp fp (mult * g) st
      let st := emitMatPBoundInnerSWAR shift K fp cp mult rest st
      emitMatPBoundColsSWARLoop shift K mult rest st

def emitMatPBoundColsSWAR (rk K : Nat) (mult : Int) (cols : List (Nat × List Int)) (st : Acc) : Acc :=
  let shift := B96 ^ (rk - 1)
  let pcols := cols.map (fun (fp, cp) => (fp, splitSignPack cp))
  emitMatPBoundColsSWARLoop shift K mult pcols st

/-! ### Depth-3 Octal `QTrie` Coalescer for `wToep` + `matToep` (4× Fewer `Trie.add` Calls!) -/

inductive QTrie where
  | empty : QTrie
  | leaf (qs : List (Int × Int)) : QTrie
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : QTrie) : QTrie

def addScaledCorr (s : Int) : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], ys => ys
  | (a, b) :: xs, [] => (s * a, s * b) :: addScaledCorr s xs []
  | (a, b) :: xs, (c, d) :: ys => (s * a + c, s * b + d) :: addScaledCorr s xs ys

def QTrie.add : Nat → Nat → Int → List (Int × Int) → QTrie → QTrie
  | 0, _, s, qs, .empty => .leaf (addScaledCorr s qs [])
  | 0, _, s, qs, .leaf old => .leaf (addScaledCorr s qs old)
  | 0, _, _, _, t => t
  | d + 1, idx, s, qs, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
      let q := idx / 8
      match idx % 8 with
      | 0 => .node (QTrie.add d q s qs c0) c1 c2 c3 c4 c5 c6 c7
      | 1 => .node c0 (QTrie.add d q s qs c1) c2 c3 c4 c5 c6 c7
      | 2 => .node c0 c1 (QTrie.add d q s qs c2) c3 c4 c5 c6 c7
      | 3 => .node c0 c1 c2 (QTrie.add d q s qs c3) c4 c5 c6 c7
      | 4 => .node c0 c1 c2 c3 (QTrie.add d q s qs c4) c5 c6 c7
      | 5 => .node c0 c1 c2 c3 c4 (QTrie.add d q s qs c5) c6 c7
      | 6 => .node c0 c1 c2 c3 c4 c5 (QTrie.add d q s qs c6) c7
      | _ => .node c0 c1 c2 c3 c4 c5 c6 (QTrie.add d q s qs c7)
  | d + 1, idx, s, qs, _ =>
      let q := idx / 8; let sub := QTrie.add d q s qs .empty
      match idx % 8 with
      | 0 => .node sub .empty .empty .empty .empty .empty .empty .empty
      | 1 => .node .empty sub .empty .empty .empty .empty .empty .empty
      | 2 => .node .empty .empty sub .empty .empty .empty .empty .empty
      | 3 => .node .empty .empty .empty sub .empty .empty .empty .empty
      | 4 => .node .empty .empty .empty .empty sub .empty .empty .empty
      | 5 => .node .empty .empty .empty .empty .empty sub .empty .empty
      | 6 => .node .empty .empty .empty .empty .empty .empty sub .empty
      | _ => .node .empty .empty .empty .empty .empty .empty .empty sub

@[inline] def pairKey (f1 f2 : Nat) : Nat :=
  let (a, b) := sort2 (sc f1) (sc f2)
  a * 43 + b

/-- Exact linear shift converting `blk = 1` (`2 * nu_d = f_{d-1} + f_{d+1}`) correlation into `blk = 0` (`f_k`). -/
def shiftNuToF : List (Int × Int) → List (Int × Int)
  | [] => []
  | (r0, _) :: rest =>
      let down := match rest with
        | [] => [(0, 0)]
        | (r1, _) :: rest2 => (2 * r1, 0) :: rest2
      let up := (0, 0) :: (r0, 0) :: rest
      addCorrLists down up

def emitQTrieFlat (blk : Nat) : Nat → Nat → QTrie → Acc → Acc
  | _, _, .empty, st => st
  | accKey, _, .leaf qs, st =>
      let wf1 := unsc (accKey / 43); let wf2 := unsc (accKey % 43)
      emitToepWeighted st blk qs [(wf1, wf2, 1)] 1
  | accKey, sh, .node c0 c1 c2 c3 c4 c5 c6 c7, st =>
      let sh8 := sh * 8
      let st := emitQTrieFlat blk accKey sh8 c0 st
      let st := emitQTrieFlat blk (accKey + sh) sh8 c1 st
      let st := emitQTrieFlat blk (accKey + 2 * sh) sh8 c2 st
      let st := emitQTrieFlat blk (accKey + 3 * sh) sh8 c3 st
      let st := emitQTrieFlat blk (accKey + 4 * sh) sh8 c4 st
      let st := emitQTrieFlat blk (accKey + 5 * sh) sh8 c5 st
      let st := emitQTrieFlat blk (accKey + 6 * sh) sh8 c6 st
      emitQTrieFlat blk (accKey + 7 * sh) sh8 c7 st

def emitQTrieGo (blk : Nat) : Nat → Nat → QTrie → Acc
  | _, _, .empty => (.empty, 0)
  | accKey, _, .leaf qs =>
      let wf1 := unsc (accKey / 43); let wf2 := unsc (accKey % 43)
      emitToepWeighted (.empty, 0) blk qs [(wf1, wf2, 1)] 1
  | accKey, sh, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
      let sh8 := sh * 8
      let a01 := mergeAcc (emitQTrieFlat blk accKey sh8 c0 (.empty, 0)) (emitQTrieFlat blk (accKey + sh) sh8 c1 (.empty, 0))
      let a23 := mergeAcc (emitQTrieFlat blk (accKey + 2 * sh) sh8 c2 (.empty, 0)) (emitQTrieFlat blk (accKey + 3 * sh) sh8 c3 (.empty, 0))
      let a45 := mergeAcc (emitQTrieFlat blk (accKey + 4 * sh) sh8 c4 (.empty, 0)) (emitQTrieFlat blk (accKey + 5 * sh) sh8 c5 (.empty, 0))
      let a67 := mergeAcc (emitQTrieFlat blk (accKey + 6 * sh) sh8 c6 (.empty, 0)) (emitQTrieFlat blk (accKey + 7 * sh) sh8 c7 (.empty, 0))
      mergeAcc (mergeAcc a01 a23) (mergeAcc a45 a67)

abbrev QTrie2 := QTrie × QTrie

@[inline] def addQTrieBlk (blk : Nat) (k : Nat) (s : Int) (qs : List (Int × Int)) : QTrie2 → QTrie2
  | (q0, q2) =>
      if blk == 0 then (QTrie.add 4 k s qs q0, q2)
      else if blk == 1 then (QTrie.add 4 k s (shiftNuToF qs) q0, q2)
      else (q0, QTrie.add 4 k s qs q2)

def addWTermsToQTrie (blk : Nat) (qs : List (Int × Int)) (mult : Int) :
    List (Nat × Nat × Int) → QTrie2 → QTrie2
  | [], acc => acc
  | (wf1, wf2, wc) :: rest, acc =>
      let acc' := if wc == 0 then acc else addQTrieBlk blk (pairKey wf1 wf2) (mult * wc) qs acc
      addWTermsToQTrie blk qs mult rest acc'

def accumMatInnerP (blk n bp : Nat) (vp : List PackedCplx) (mult : Int) :
    List (Nat × List PackedCplx) → QTrie2 → QTrie2
  | [], acc => acc
  | (bq, vq) :: rest, acc =>
      let qs := sumCrosscorrPacked n vp vq
      accumMatInnerP blk n bp vp mult rest (addQTrieBlk blk (pairKey bp bq) mult qs acc)

def accumMatLoopP (blk n : Nat) (mult : Int) :
    List (Nat × List PackedCplx) → QTrie2 → QTrie2
  | [], acc => acc
  | (bp, vp) :: rest, acc =>
      let qs := sumAutocorrPacked n vp
      let acc := addQTrieBlk blk (pairKey bp bp) mult qs acc
      accumMatLoopP blk n mult rest (accumMatInnerP blk n bp vp mult rest acc)

def accumMatLoop (blk n : Nat) (mult : Int) (cols : List (Nat × List (List Int × List Int))) (acc : QTrie2) : QTrie2 :=
  let pcols := cols.map (fun (b, vp) => (b, vp.map (fun (r, i) => (splitSignPack r, splitSignPack i))))
  accumMatLoopP blk n mult pcols acc

def foldOptQTrie {α : Type} (f : QTrie2 → α → Option QTrie2) : List α → QTrie2 → Option QTrie2
  | [], st => some st
  | x :: xs, st => match f st x with | none => none | some st' => foldOptQTrie f xs st'

def foldChunkGramGo (f : Acc → List (Nat × Nat × List Int) → Option Acc) :
    List (List (Nat × Nat × List Int)) → Nat → Acc → List Acc → Option Acc
  | [], _, cur, accs => some (mergeAccs (cur :: accs))
  | x :: xs, rem, cur, accs =>
      if x.length > 12 then
        match f (.empty, 0) x with
        | none => none
        | some big => foldChunkGramGo f xs rem cur (big :: accs)
      else match rem with
        | 0 =>
            match f (.empty, 0) x with
            | none => none
            | some cur' => foldChunkGramGo f xs 15 cur' (cur :: accs)
        | r + 1 =>
            match f cur x with
            | none => none
            | some cur' => foldChunkGramGo f xs r cur' accs

def mapMergeGram (f : Acc → List (Nat × Nat × List Int) → Option Acc)
    (xs : List (List (Nat × Nat × List Int))) : Option Acc :=
  foldChunkGramGo f xs 16 (.empty, 0) []

def foldChunkGo {α : Type} (f : Acc → α → Option Acc) : List α → Nat → Acc → List Acc → Option Acc
  | [], _, cur, accs => some (mergeAccs (cur :: accs))
  | x :: xs, 0, cur, accs =>
      match f (.empty, 0) x with
      | none => none
      | some cur' => foldChunkGo f xs 15 cur' (cur :: accs)
  | x :: xs, rem + 1, cur, accs =>
      match f cur x with
      | none => none
      | some cur' => foldChunkGo f xs rem cur' accs

def mapMergeChunk {α : Type} (f : Acc → α → Option Acc) (xs : List α) : Option Acc :=
  foldChunkGo f xs 16 (.empty, 0) []

def runCertFast (bb : Box15) (c : M345Cert) : Option Acc := do
  let st0 : Acc := (.empty, 0)
  let st0 ← foldOpt (fun st (k, y) =>
    if 1 ≤ k && k ≤ 21 then
      let ak := fc false k; let bk := fc true k; let s := M200S2 * y
      some (addMono (addMono (addMono (addVMono st k 0 0 s)
        ak ak ak ak (-s)) ak ak bk bk (-2 * s)) bk bk bk bk (-s))
    else none) c.zeroParseval st0
  let st0 ← foldOpt stepScalar c.scalars st0
  let st0 ← foldOpt (fun st (k, al, be, ga) =>
    if 1 ≤ k && k ≤ 208 && 0 ≤ al && be * be + ga * ga ≤ al * al then
      let ak := fc false k; let bk := fc true k
      let sal := M200S2 * al; let sbe := M200S2 * be; let sga := M200S2 * ga
      some (addMono (addMono (addVMono (addConst st (sal + sbe)) k 0 0 (sal - sbe))
        0 0 ak ak (2 * sga)) 0 0 bk bk (2 * sga))
    else none) c.soc3 st0
  let st0 ← foldOpt (fun st (r, k, al, be, ga) =>
    if 1 ≤ r && r ≤ 21 && 1 ≤ k && k ≤ 21 && 0 ≤ al && be * be + ga * ga ≤ al * al then
      let br := fc true r; let ak := fc false k; let bk := fc true k
      let sal := M200S2 * al; let sbe := M200S2 * be; let sga := M200S2 * ga
      some (addMono (addMono (addMono (addVMono st k br br (sal + sbe))
        0 0 br br (sal - sbe)) br br ak ak (2 * sga)) br br bk bk (2 * sga))
    else none) c.soc3Z st0
  let st0 ← foldOpt (fun st (r, k, al, be, ga) =>
    if 1 ≤ r && r ≤ 21 && 1 ≤ k && k ≤ 21 && 0 ≤ al && be * be + ga * ga ≤ al * al then
      let ar := fc false r; let ak := fc false k; let bk := fc true k
      let sal := M200S2 * al; let sbe := M200S2 * be; let sga := M200S2 * ga
      some (addMono (addMono (addMono (addVMono st k ar ar (sal + sbe))
        0 0 ar ar (sal - sbe)) ar ar ak ak (2 * sga)) ar ar bk bk (2 * sga))
    else none) c.soc3U st0
  let qW ← foldOptQTrie (fun qs2 (blk, wp, vecs) => do
    if blk > 2 then none
    let (wTerms, multW, isFine) ← wPolyDecode bb wp
    let mult := blkMult blk * multW
    let maxLen := if isFine then (if blk == 1 then 208 else 209) else (if blk == 1 then 21 else 22)
    match vecs with
    | [] => some qs2
    | (r0, _) :: _ =>
        let n := r0.length
        if 1 ≤ n && n ≤ maxLen && vecs.length ≤ 50 &&
           vecs.all (fun (r, i) => r.length == n && i.length == n && vecBounded r && vecBounded i) then
          some (addWTermsToQTrie blk (sumAutocorrSWAR n vecs) mult wTerms qs2)
        else none) c.wToep (.empty, .empty)
  let (q0, q2) ← foldOptQTrie (fun qs2 (blk, basis, facs) =>
    if blk ≤ 2 && basis.all smallFac then
      let maxLen := if blk == 1 then 21 else 22
      let mult := blkMult blk * BSCALE2
      let m := basis.length
      match facs with
      | [] => some qs2
      | f0 :: _ =>
          match f0 with
          | [] => some qs2
          | (r0, _) :: _ =>
              let n := r0.length
              if 1 ≤ n && n ≤ maxLen && facs.length ≤ 100 &&
                 facs.all (fun fac => fac.length == m &&
                   fac.all (fun (r, i) => r.length == n && i.length == n && vecBounded r && vecBounded i)) then
                let cols := transposeModes m facs
                some (accumMatLoop blk n mult (basis.zip cols) qs2)
              else none
    else none) c.matToep qW
  let stWM := mergeAcc (emitQTrieGo 0 0 1 q0) (emitQTrieGo 2 0 1 q2)
  let stG ← mapMergeGram (fun st cols =>
    match cols with
    | [] => some st
    | (_, _, v0) :: _ =>
        let rk := v0.length
        let allDeg1 := cols.all (fun (f1, f2, _) => f1 == 0 && validFac f2)
        let allSmall := cols.all (fun (f1, f2, _) => smallFac f1 && smallFac f2)
        if rk ≤ 1000 && allColsSameLen rk cols && cols.all (fun (_, _, v) => vecBounded v) && (allDeg1 || allSmall) then
          some (emitGramColsSWAR rk M200S2 cols st)
        else none) c.gramCols
  let stWG ← mapMergeChunk (fun st (wp, cols) => do
    let (wTerms, multW, _) ← wPolyDecode bb wp
    match cols with
    | [] => some st
    | (_, v0) :: _ =>
        let rk := v0.length
        if rk ≤ 1000 && cols.all (fun (f, v) => smallFac f && v.length == rk && vecBounded v) then
          some (emitWGramColsSWAR rk wTerms (M200 * multW) cols st)
        else none) c.wGramCols
  let stC : Acc ← match c.cabCols with
    | none => some (Trie.empty, 0)
    | some (colsA, colsB) =>
        let kc := colsA.length
        if kc == colsB.length && 1 ≤ kc && kc ≤ 32 then
          match colsA with
          | [] => some (Trie.empty, 0)
          | v0 :: _ =>
              let rk := v0.length
              if rk ≤ 1000 && colsA.all (fun v => v.length == rk && vecBounded v) &&
                 colsB.all (fun v => v.length == rk && vecBounded v) then
                some (emitCabColsSWAR rk M100S2 colsA colsB (Trie.empty, 0))
              else none
        else none
  let stPS ← mapMerge (fun (k, cols) =>
    if 1 ≤ k && k ≤ 21 then
      match cols with
      | [] => some (Trie.empty, 0)
      | (_, c0, _) :: _ =>
          let rk := c0.length
          if rk ≤ 1000 && cols.all (fun (fp, cp, dp) => smallFac fp && cp.length == rk && dp.length == rk &&
              vecBounded cp && vecBounded dp) then
            some (emitMatPSchurColsSWAR rk k M200S2 cols (Trie.empty, 0))
          else none
    else none) c.matPSchur
  let stPB : Acc ← match c.matPBound with
    | none => some (Trie.empty, 0)
    | some (K, cols) =>
        if K ≤ 21 then
          match cols with
          | [] => some (Trie.empty, 0)
          | (_, c0) :: _ =>
              let rk := c0.length
              if rk ≤ 1000 && cols.all (fun (fp, cp) => smallFac fp && cp.length == rk && vecBounded cp) then
                some (emitMatPBoundColsSWAR rk K M2S2 cols (Trie.empty, 0))
              else none
        else none
  some (mergeAccs [st0, stWM, stG, stWG, stC, stPS, stPB])

def checkCertFastL1 (bb : Box15) (c : M345Cert) (eps : List (Nat × Nat)) : Bool :=
  match runCertFast bb c, runEndpoints eps with
  | some st, some stEp => checkNegSumL1 (mergeAcc (scaleAcc BSCALE2 st) stEp)
  | _, _ => false

def checkPartEq (bb : Box15) (c : M345Cert) (neg : Acc) : Bool :=
  match runCertFast bb c with
  | some st => Trie.isZero (Trie.merge 10 st.1 neg.1) && decide (st.2 + neg.2 == 0)
  | none => false

def checkPartCloseL1 (bb : Box15) (c : M345Cert) (eps : List (Nat × Nat)) (negs : List Acc) : Bool :=
  match runCertFast bb c, runEndpoints eps with
  | some st, some stEp =>
      let totReg := mergeAcc st (negAcc (mergeAccs negs))
      checkNegSumL1 (mergeAcc (scaleAcc BSCALE2 totReg) stEp)
  | _, _ => false

/-! ### Zero-`Trie.add` DFS-Ordered Pair-Stream Checkers (`checkPartEqP` & `checkPartCloseL1P`) -/

abbrev PairsAcc := List (Nat × Nat × Int) × Int

def eqNegPairs : List (Nat × Nat × Int) → List (Nat × Nat × Int) → Bool
  | [], [] => true
  | (_, k1, v1) :: xs, (_, k2, v2) :: ys =>
      if k1 == k2 && v1 + v2 == 0 then eqNegPairs xs ys else false
  | _, _ => false

def negPairsGo : List (Nat × Nat × Int) → List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | [], acc => acc.reverse
  | (d, k, v) :: rest, acc => negPairsGo rest ((d, k, -v) :: acc)

def scalePairsGo (s : Int) : List (Nat × Nat × Int) → List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | [], acc => acc.reverse
  | (d, k, v) :: rest, acc => scalePairsGo s rest ((d, k, s * v) :: acc)

def mergePairsGo : Nat → List (Nat × Nat × Int) → List (Nat × Nat × Int) →
    List (Nat × Nat × Int) → Option (List (Nat × Nat × Int))
  | 0, [], [], acc => some acc.reverse
  | 0, _, _, _ => none
  | _ + 1, [], ys, acc => some (acc.reverseAux ys)
  | _ + 1, xs, [], acc => some (acc.reverseAux xs)
  | f + 1, (d1, k1, v1) :: xs, (d2, k2, v2) :: ys, acc =>
      if Nat.blt d1 d2 then mergePairsGo f xs ((d2, k2, v2) :: ys) ((d1, k1, v1) :: acc)
      else if Nat.blt d2 d1 then mergePairsGo f ((d1, k1, v1) :: xs) ys ((d2, k2, v2) :: acc)
      else if k1 == k2 then
        let s := v1 + v2
        if s == 0 then mergePairsGo f xs ys acc
        else mergePairsGo f xs ys ((d1, k1, s) :: acc)
      else none

def mergePairsAcc (a b : PairsAcc) : Option PairsAcc :=
  match mergePairsGo (a.1.length + b.1.length + 1) a.1 b.1 [] with
  | some ps => some (ps, a.2 + b.2)
  | none => none

def mergePairsPair : List PairsAcc → Option (List PairsAcc)
  | [] => some []
  | [a] => some [a]
  | a :: b :: rest =>
      match mergePairsAcc a b, mergePairsPair rest with
      | some ab, some rs => some (ab :: rs)
      | _, _ => none

def mergePairsLoop : Nat → List PairsAcc → Option PairsAcc
  | _, [] => some ([], 0)
  | _, [a] => some a
  | 0, _ => none
  | f + 1, xs =>
      match mergePairsPair xs with
      | some xs' => mergePairsLoop f xs'
      | none => none

def absSumPairsGo : List (Nat × Nat × Int) → Int → Int
  | [], acc => acc
  | (_, _, v) :: rest, acc => absSumPairsGo rest (acc + (v.natAbs : Int))

def checkPartEqP (bb : Box15) (c : M345Cert) (negP : PairsAcc) : Bool :=
  match runCertFast bb c with
  | some st => eqNegPairs st.1.toPairs negP.1 && decide (st.2 + negP.2 == 0)
  | none => false

def checkPartCloseL1P (bb : Box15) (c : M345Cert) (eps : List (Nat × Nat)) (negs : List PairsAcc) : Bool :=
  match runCertFast bb c, runEndpoints eps, mergePairsLoop 10 negs with
  | some st, some stEp, some negTot =>
      let stP : PairsAcc := (st.1.toPairs, st.2)
      let negFlip : PairsAcc := (negPairsGo negTot.1 [], -negTot.2)
      match mergePairsAcc stP negFlip with
      | none => false
      | some reg =>
          let scReg : PairsAcc := (scalePairsGo BSCALE2 reg.1 [], BSCALE2 * reg.2)
          let epP : PairsAcc := (stEp.1.toPairs, stEp.2)
          match mergePairsAcc scReg epP with
          | none => false
          | some tot => decide (tot.2 + absSumPairsGo tot.1 0 < 0)
  | _, _, _ => false

/-! ### 16-Bucket DFS-Ordered Pair-Stream Checkers (Max Bucket ≤ 800, Zero `deep recursion`!) -/

abbrev BucketsAcc := List (List (Nat × Nat × Int)) × Int

def Trie.toBuckets4 (d dfs key sh : Nat) : Trie → List (List (Nat × Nat × Int))
  | .empty => [[], [], [], []]
  | .leaf rem v =>
      if v == 0 then [[], [], [], []]
      else
        let entry := (finishDfs (d + 1) dfs rem, key + rem * sh, v)
        match rem % 4 with
        | 0 => [[entry], [], [], []]
        | 1 => [[], [entry], [], []]
        | 2 => [[], [], [entry], []]
        | _ => [[], [], [], [entry]]
  | .node c0 c1 c2 c3 =>
      let sh4 := sh * 4; let d4 := dfs * 4
      [Trie.toPairsGo d d4 key sh4 c0 [],
       Trie.toPairsGo d (d4 + 1) (key + sh) sh4 c1 [],
       Trie.toPairsGo d (d4 + 2) (key + 2 * sh) sh4 c2 [],
       Trie.toPairsGo d (d4 + 3) (key + 3 * sh) sh4 c3 []]

def Trie.toBuckets16 : Trie → List (List (Nat × Nat × Int))
  | .empty => [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
  | .leaf rem v =>
      let z4 : List (List (Nat × Nat × Int)) := [[], [], [], []]
      let b := rem % 4
      let sub := Trie.toBuckets4 8 b b 4 (.leaf (rem / 4) v)
      match b with
      | 0 => sub ++ z4 ++ z4 ++ z4
      | 1 => z4 ++ sub ++ z4 ++ z4
      | 2 => z4 ++ z4 ++ sub ++ z4
      | _ => z4 ++ z4 ++ z4 ++ sub
  | .node c0 c1 c2 c3 =>
      Trie.toBuckets4 8 0 0 4 c0 ++
      Trie.toBuckets4 8 1 1 4 c1 ++
      Trie.toBuckets4 8 2 2 4 c2 ++
      Trie.toBuckets4 8 3 3 4 c3

def negPairs : List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | [] => []
  | (d, k, v) :: rest => (d, k, -v) :: negPairs rest

def scalePairs (s : Int) : List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | [] => []
  | (d, k, v) :: rest => (d, k, s * v) :: scalePairs s rest

def mergePairsFuel : Nat → List (Nat × Nat × Int) → List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, (d1, k1, v1) :: xs, (d2, k2, v2) :: ys =>
      if Nat.blt d1 d2 then (d1, k1, v1) :: mergePairsFuel f xs ((d2, k2, v2) :: ys)
      else if Nat.blt d2 d1 then (d2, k2, v2) :: mergePairsFuel f ((d1, k1, v1) :: xs) ys
      else if k1 == k2 then
        let s := v1 + v2
        if s == 0 then mergePairsFuel f xs ys else (d1, k1, s) :: mergePairsFuel f xs ys
      else (d1, k1, v1) :: mergePairsFuel f xs ((d2, k2, v2) :: ys)

def mergePairs (xs ys : List (Nat × Nat × Int)) : List (Nat × Nat × Int) :=
  mergePairsFuel 4096 xs ys

def eqNegBuckets : List (List (Nat × Nat × Int)) → List (List (Nat × Nat × Int)) → Bool
  | [], [] => true
  | b1 :: bs1, b2 :: bs2 => if eqNegPairs b1 b2 then eqNegBuckets bs1 bs2 else false
  | _, _ => false

def mergeBucketsList : List (List (Nat × Nat × Int)) → List (List (Nat × Nat × Int)) →
    List (List (Nat × Nat × Int))
  | [], ys => ys
  | xs, [] => xs
  | b1 :: bs1, b2 :: bs2 => mergePairs b1 b2 :: mergeBucketsList bs1 bs2

def mergeBucketsAcc (a b : BucketsAcc) : BucketsAcc :=
  (mergeBucketsList a.1 b.1, a.2 + b.2)

def mergeBucketsPair : List BucketsAcc → List BucketsAcc
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeBucketsAcc a b :: mergeBucketsPair rest

def mergeBucketsLoop : Nat → List BucketsAcc → BucketsAcc
  | _, [] => ([[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], 0)
  | _, [a] => a
  | 0, a :: xs => xs.foldl mergeBucketsAcc a
  | f + 1, xs => mergeBucketsLoop f (mergeBucketsPair xs)

def absSumBuckets : List (List (Nat × Nat × Int)) → Int
  | [] => 0
  | b :: bs => absSumPairsGo b 0 + absSumBuckets bs

def checkPartEqB (bb : Box15) (c : M345Cert) (negB : BucketsAcc) : Bool :=
  match runCertFast bb c with
  | some st => eqNegBuckets st.1.toBuckets16 negB.1 && decide (st.2 + negB.2 == 0)
  | none => false

def checkPartCloseL1B (bb : Box15) (c : M345Cert) (eps : List (Nat × Nat)) (negs : List BucketsAcc) : Bool :=
  match runCertFast bb c, runEndpoints eps with
  | some st, some stEp =>
      let negTot := mergeBucketsLoop 10 negs
      let stB : BucketsAcc := (st.1.toBuckets16, st.2)
      let negFlip : BucketsAcc := (negTot.1.map negPairs, -negTot.2)
      let reg := mergeBucketsAcc stB negFlip
      let scReg : BucketsAcc := (reg.1.map (scalePairs BSCALE2), BSCALE2 * reg.2)
      let epB : BucketsAcc := (stEp.1.toBuckets16, stEp.2)
      let tot := mergeBucketsAcc scReg epB
      decide (tot.2 + absSumBuckets tot.1 < 0)
  | _, _ => false

end C1aLower.A1.M345
