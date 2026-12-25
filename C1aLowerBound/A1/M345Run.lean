/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345Emit
public import C1aLowerBound.A1.M345EndpointData

/-!
# Certificate AST & Reference Pure-`Int` Verifier for `M345 V4` (`C1a ≥ 143/100`)

Zero Mathlib. Unifies ALL 47 leaves of `C1a >= 143/100` (and `1.42`, `1.405`)
with zero OBBT, zero 2D Toeplitz, zero matrix completion!
Common regular scale: `200 * 10^8` (`200 * BSCALE2`).
Close scale: `scaleAcc BSCALE2 regular + endpoints` (`200 * 10^{16}`).
-/

@[expose] public section

namespace C1aLower.A1.M345

@[inline] def validFac (c : Nat) : Bool :=
  c == 0 || (1 ≤ c && c ≤ 208) || (209 ≤ c && c ≤ 416)

@[inline] def smallFac (c : Nat) : Bool :=
  c == 0 || (1 ≤ c && c ≤ 21) || (209 ≤ c && c ≤ 229)

def M200 : Int := 200
def M200S2 : Int := 200 * BSCALE2
def M100S2 : Int := 100 * BSCALE2
def M2S2 : Int := 2 * BSCALE2

inductive ScalarTerm where
  | constHalf (w : Nat)
  | b1 (w : Nat)
  | a1u1 (w : Nat)
  | b1z1 (w : Nat)
  | uz1 (k w : Nat)
  | vk (k w : Nat)
  | v2z (r k w : Nat)
  | v2u (r k w : Nat)
  | uzwNN (K i j w : Nat)
  | parseval (Kf w : Nat)
  | parsevalZ (r K w : Nat)
  | parsevalU (r K w : Nat)
  deriving Repr

inductive WPoly where
  | one
  | boxLo (r : Nat)
  | boxHi (r : Nat)
  | boxQ (r : Nat)
  deriving Repr

/-- Decodes a nonnegative weight tag `WPoly` into `(terms, multW, isFine)` at scale `BSCALE2` (`10^8`). -/
def wPolyDecode (bb : Box15) : WPoly → Option (List (Nat × Nat × Int) × Int × Bool)
  | .one => some ([(0, 0, 1)], BSCALE2, true)
  | .boxLo r =>
      if 1 ≤ r && r ≤ 15 then
        let (lo, _) := bb.get r
        some ([(0, 0, -lo), (0, fc true r, BSCALE)], BSCALE, false)
      else none
  | .boxHi r =>
      if 1 ≤ r && r ≤ 15 then
        let (_, hi) := bb.get r
        some ([(0, 0, hi), (0, fc true r, -BSCALE)], BSCALE, false)
      else none
  | .boxQ r =>
      if 1 ≤ r && r ≤ 15 then
        let (lo, hi) := bb.get r
        some ([(0, 0, -(lo * hi)), (0, fc true r, BSCALE * (lo + hi)),
               (fc true r, fc true r, -BSCALE2)], 1, false)
      else none

@[inline] def blkMult : Nat → Int
  | 0 => 200
  | 1 => 100
  | _ => 2

structure M345Cert where
  zeroParseval : List (Nat × Int) := []
  scalars      : List ScalarTerm := []
  soc3         : List (Nat × Int × Int × Int) := []
  soc3Z        : List (Nat × Nat × Int × Int × Int) := []
  soc3U        : List (Nat × Nat × Int × Int × Int) := []
  wToep        : List (Nat × WPoly × List (List Int × List Int)) := []
  matToep      : List (Nat × List Nat × List (List (List Int × List Int))) := []
  gramCols     : List (List (Nat × Nat × List Int)) := []
  wGramCols    : List (WPoly × List (Nat × List Int)) := []
  cabCols      : Option (List (List Int) × List (List Int)) := none
  matPSchur    : List (Nat × List (Nat × List Int × List Int)) := []
  matPBound    : Option (Nat × List (Nat × List Int)) := none
  deriving Repr

def addParsevalLoop (w : Int) : Nat → Acc → Acc
  | 0, st => st
  | k + 1, st => addParsevalLoop w k (addVMono st (k + 1) 0 0 (-200 * w))

def addParsevalFacLoop (f : Nat) (w : Int) : Nat → Acc → Acc
  | 0, st => st
  | k + 1, st => addParsevalFacLoop f w k (addVMono st (k + 1) f f (-200 * w))

/-- All scalar terms emitted at uniform common scale `200 * BSCALE2` (`2 * 10^{10}`). -/
def stepScalar (st : Acc) : ScalarTerm → Option Acc
  | .constHalf w => some (addConst st (M100S2 * (w : Int)))
  | .b1 w => some (addMono st 0 0 0 (fc true 1) (M200S2 * (w : Int)))
  | .a1u1 w =>
      let a1 := fc false 1; let s := M200S2 * (w : Int)
      some (addMono (addMono st 0 0 0 a1 s) 0 0 a1 a1 (-s))
  | .b1z1 w =>
      let b1 := fc true 1; let s := M200S2 * (w : Int)
      some (addMono (addMono st 0 0 0 b1 s) 0 0 b1 b1 (-s))
  | .uz1 k w =>
      if 1 ≤ k && k ≤ 208 then
        let ak := fc false k; let bk := fc true k; let s := M200S2 * (w : Int)
        some (addMono (addMono (addConst st s) 0 0 ak ak (-s)) 0 0 bk bk (-s))
      else none
  | .vk k w => if 1 ≤ k && k ≤ 208 then some (addVMono st k 0 0 (M200S2 * (w : Int))) else none
  | .v2z r k w =>
      if 1 ≤ r && r ≤ 21 && 1 ≤ k && k ≤ 21 then
        let br := fc true r; some (addVMono st k br br (M200S2 * (w : Int)))
      else none
  | .v2u r k w =>
      if 1 ≤ r && r ≤ 21 && 1 ≤ k && k ≤ 21 then
        let ar := fc false r; some (addVMono st k ar ar (M200S2 * (w : Int)))
      else none
  | .uzwNN K i j w =>
      if K ≤ 21 && 1 ≤ i && i ≤ j && j ≤ 2 * K then
        let fi := if i ≤ K then fc false i else fc true (i - K)
        let fj := if j ≤ K then fc false j else fc true (j - K)
        some (addMono st fi fi fj fj (M200S2 * (w : Int)))
      else none
  | .parseval Kf w =>
      if Kf ≤ 208 then
        let s := M2S2 * (w : Int)
        some (addParsevalLoop s Kf (addConst st (44 * s)))
      else none
  | .parsevalZ r K w =>
      if 1 ≤ r && r ≤ 21 && K ≤ 21 then
        let br := fc true r; let s := M2S2 * (w : Int)
        some (addParsevalFacLoop br s K (addMono st 0 0 br br (44 * s)))
      else none
  | .parsevalU r K w =>
      if 1 ≤ r && r ≤ 21 && K ≤ 21 then
        let ar := fc false r; let s := M2S2 * (w : Int)
        some (addParsevalFacLoop ar s K (addMono st 0 0 ar ar (44 * s)))
      else none

def foldOpt {α : Type} (f : Acc → α → Option Acc) : List α → Acc → Option Acc
  | [], st => some st
  | x :: xs, st => match f st x with
      | none => none
      | some st' => foldOpt f xs st'

def emitMatToepInner (blk : Nat) (bp : Nat) (rp ip : List Int) (mult : Int) :
    List (Nat × List Int × List Int) → Acc → Acc
  | [], st => st
  | (bq, rq, iq) :: rest, st =>
      let st := emitToepWeighted st blk (crosscorr rp ip rq iq) [(bp, bq, 1)] mult
      emitMatToepInner blk bp rp ip mult rest st

def emitMatToepOne (blk : Nat) (mult : Int) : List (Nat × List Int × List Int) → Acc → Acc
  | [], st => st
  | (bp, rp, ip) :: rest, st =>
      let st := emitToepWeighted st blk (autocorr rp ip) [(bp, bp, 1)] mult
      let st := emitMatToepInner blk bp rp ip mult rest st
      emitMatToepOne blk mult rest st

def zipBasisFac : List Nat → List (List Int × List Int) → Option (List (Nat × List Int × List Int))
  | [], [] => some []
  | b :: bs, (r, i) :: fs => do
      let rest ← zipBasisFac bs fs
      some ((b, r, i) :: rest)
  | _, _ => none

def allColsSameLen (rk : Nat) (cols : List (Nat × Nat × List Int)) : Bool :=
  cols.all (fun (_, _, v) => v.length == rk)

def runCert (bb : Box15) (c : M345Cert) : Option Acc := do
  let st : Acc := (.empty, 0)
  let st ← foldOpt (fun st (k, y) =>
    if 1 ≤ k && k ≤ 21 then
      let ak := fc false k; let bk := fc true k; let s := M200S2 * y
      some (addMono (addMono (addMono (addVMono st k 0 0 s)
        ak ak ak ak (-s)) ak ak bk bk (-2 * s)) bk bk bk bk (-s))
    else none) c.zeroParseval st
  let st ← foldOpt stepScalar c.scalars st
  let st ← foldOpt (fun st (k, al, be, ga) =>
    if 1 ≤ k && k ≤ 208 && 0 ≤ al && be * be + ga * ga ≤ al * al then
      let ak := fc false k; let bk := fc true k
      let sal := M200S2 * al; let sbe := M200S2 * be; let sga := M200S2 * ga
      some (addMono (addMono (addVMono (addConst st (sal + sbe)) k 0 0 (sal - sbe))
        0 0 ak ak (2 * sga)) 0 0 bk bk (2 * sga))
    else none) c.soc3 st
  let st ← foldOpt (fun st (r, k, al, be, ga) =>
    if 1 ≤ r && r ≤ 21 && 1 ≤ k && k ≤ 21 && 0 ≤ al && be * be + ga * ga ≤ al * al then
      let br := fc true r; let ak := fc false k; let bk := fc true k
      let sal := M200S2 * al; let sbe := M200S2 * be; let sga := M200S2 * ga
      some (addMono (addMono (addMono (addVMono st k br br (sal + sbe))
        0 0 br br (sal - sbe)) br br ak ak (2 * sga)) br br bk bk (2 * sga))
    else none) c.soc3Z st
  let st ← foldOpt (fun st (r, k, al, be, ga) =>
    if 1 ≤ r && r ≤ 21 && 1 ≤ k && k ≤ 21 && 0 ≤ al && be * be + ga * ga ≤ al * al then
      let ar := fc false r; let ak := fc false k; let bk := fc true k
      let sal := M200S2 * al; let sbe := M200S2 * be; let sga := M200S2 * ga
      some (addMono (addMono (addMono (addVMono st k ar ar (sal + sbe))
        0 0 ar ar (sal - sbe)) ar ar ak ak (2 * sga)) ar ar bk bk (2 * sga))
    else none) c.soc3U st
  let st ← foldOpt (fun st (blk, wp, vecs) => do
    if blk > 2 then none
    let (wTerms, multW, isFine) ← wPolyDecode bb wp
    let mult := blkMult blk * multW
    let maxLen := if isFine then (if blk == 1 then 208 else 209) else (if blk == 1 then 21 else 22)
    foldOpt (fun st (reV, imV) =>
      if reV.length == imV.length && 1 ≤ reV.length && reV.length ≤ maxLen then
        some (emitToepWeighted st blk (autocorr reV imV) wTerms mult)
      else none) vecs st) c.wToep st
  let st ← foldOpt (fun st (blk, basis, facs) =>
    if blk ≤ 2 && basis.all smallFac then
      let maxLen := if blk == 1 then 21 else 22
      let mult := blkMult blk * BSCALE2
      foldOpt (fun st fac => do
        let z ← zipBasisFac basis fac
        match z with
        | [] => some st
        | (_, r0, _) :: _ =>
            let n := r0.length
            if 1 ≤ n && n ≤ maxLen && z.all (fun (_, r, i) => r.length == n && i.length == n) then
              some (emitMatToepOne blk mult z st)
            else none) facs st
    else none) c.matToep st
  let st ← foldOpt (fun st cols =>
    match cols with
    | [] => some st
    | (_, _, v0) :: _ =>
        let rk := v0.length
        let allDeg1 := cols.all (fun (f1, f2, _) => f1 == 0 && validFac f2)
        let allSmall := cols.all (fun (f1, f2, _) => smallFac f1 && smallFac f2)
        if allColsSameLen rk cols && (allDeg1 || allSmall) then
          some (emitGramCols M200S2 cols st)
        else none) c.gramCols st
  let st ← foldOpt (fun st (wp, cols) => do
    let (wTerms, multW, _) ← wPolyDecode bb wp
    match cols with
    | [] => some st
    | (_, v0) :: _ =>
        let rk := v0.length
        if cols.all (fun (f, v) => smallFac f && v.length == rk) then
          some (emitWGramCols wTerms (M200 * multW) cols st)
        else none) c.wGramCols st
  let st ← match c.cabCols with
    | none => some st
    | some (colsA, colsB) =>
        let kc := colsA.length
        if kc == colsB.length && 1 ≤ kc && kc ≤ 32 then
          match colsA with
          | [] => some st
          | v0 :: _ =>
              let rk := v0.length
              if colsA.all (fun v => v.length == rk) && colsB.all (fun v => v.length == rk) then
                some (emitCabCols M100S2 colsA colsB st)
              else none
        else none
  let st ← foldOpt (fun st (k, cols) =>
    if 1 ≤ k && k ≤ 21 then
      match cols with
      | [] => some st
      | (_, c0, _) :: _ =>
          let rk := c0.length
          if cols.all (fun (fp, cp, dp) => smallFac fp && cp.length == rk && dp.length == rk) then
            some (emitMatPSchurCols k M200S2 cols st)
          else none
    else none) c.matPSchur st
  let st ← match c.matPBound with
    | none => some st
    | some (K, cols) =>
        if K ≤ 21 then
          match cols with
          | [] => some st
          | (_, c0) :: _ =>
              let rk := c0.length
              if cols.all (fun (fp, cp) => smallFac fp && cp.length == rk) then
                some (emitMatPBoundCols K M2S2 cols st)
              else none
        else none
  some st

def runEndpoints (eps : List (Nat × Nat)) : Option Acc :=
  foldOpt (fun st (epId, w) => do
    let spec ← getEpSpec epId
    some (emitEndpoint spec w st)) eps (.empty, 0)

end C1aLower.A1.M345
