/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345Core

/-!
# Pure-`Int` Emitters for All 9 Unified `Master3Body V2` Cone Families (`M345Emit`)

Zero Mathlib, zero `Array`, zero `Rat`.
Mirrors `m345_exact_verify.py` 1-to-1!
-/

@[expose] public section

namespace C1aLower.A1.M345

def fTerms1D (d : Int) : List (Nat × Nat × Int) × List (Nat × Nat × Int) :=
  let ad := d.natAbs
  let sgn : Int := if d > 0 then 1 else if d < 0 then -1 else 0
  if d == 0 then ([(0, 0, 1)], [])
  else ([(0, fc false ad, 1)], [(0, fc true ad, -sgn)])

/-- Exact integer terms `(f1, f2, coeff)` for 1D Toeplitz entry at signed lag `d`:
- `blk = 0`: `f_d` (scale 1)
- `blk = 1`: `2 * nu_d` (scale 2)
- `blk = 2`: `100 * (144/100 - g)_d` (scale 100; `100 * (144/100 - 1) = 44`) -/
def blkTerms1D (blk : Nat) (d : Int) : List (Nat × Nat × Int) × List (Nat × Nat × Int) :=
  if blk == 0 then fTerms1D d
  else if blk == 1 then
    let (r1, i1) := fTerms1D (d - 1)
    let (r2, i2) := fTerms1D (d + 1)
    (r1 ++ r2, i1 ++ i2)
  else
    let ad := d.natAbs
    let sgn : Int := if d > 0 then 1 else if d < 0 then -1 else 0
    if d == 0 then ([(0, 0, 44)], [])
    else
      ([(fc false ad, fc false ad, -100), (fc true ad, fc true ad, 100)],
       [(fc false ad, fc true ad, 200 * sgn)])

def addMonoTerms (st : Acc) (wf1 wf2 : Nat) (vBase : Int) : List (Nat × Nat × Int) → Acc
  | [] => st
  | (tf1, tf2, tc) :: rest =>
      addMonoTerms (addMono st wf1 wf2 tf1 tf2 (vBase * tc)) wf1 wf2 vBase rest

def emitToepLag (st : Acc) (blk d : Nat) (qr qi mult : Int) : List (Nat × Nat × Int) → Acc
  | [] => st
  | (wf1, wf2, wc) :: rest =>
      let st :=
        if wc == 0 then st
        else
          let (rTs, iTs) := blkTerms1D blk (d : Int)
          let scD := if d == 0 then mult else 2 * mult
          let st := if qr != 0 then addMonoTerms st wf1 wf2 (scD * wc * qr) rTs else st
          if d > 0 && qi != 0 then addMonoTerms st wf1 wf2 (scD * wc * qi) iTs else st
      emitToepLag st blk d qr qi mult rest

def emitToepWeightedLoop (blk : Nat) (wTerms : List (Nat × Nat × Int)) (mult : Int) :
    Nat → List (Int × Int) → Acc → Acc
  | _, [], st => st
  | d, (qr, qi) :: qs, st =>
      let st := if qr == 0 && qi == 0 then st else emitToepLag st blk d qr qi mult wTerms
      emitToepWeightedLoop blk wTerms mult (d + 1) qs st

def emitToepWeighted (st : Acc) (blk : Nat) (qs : List (Int × Int))
    (wTerms : List (Nat × Nat × Int)) (mult : Int) : Acc :=
  emitToepWeightedLoop blk wTerms mult 0 qs st

def addCorrLists : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | (a, b) :: xs, (c, d) :: ys => (a + c, b + d) :: addCorrLists xs ys
  | xs, [] => xs
  | [], ys => ys

/-- Column-transposed real Gram emitter: `cols` has entries `(f1, f2, colVec)` of equal length `rk`.
Adds `mult * ∑_{r < rk} (∑_i colVec_i[r] * f1_i * f2_i)^2`. -/
def emitGramInner (fi1 fi2 : Nat) (ci : List Int) (mult : Int) :
    List (Nat × Nat × List Int) → Acc → Acc
  | [], st => st
  | (fj1, fj2, cj) :: rest, st =>
      let g := dotList ci cj
      let st := if g == 0 then st else addMono st fi1 fi2 fj1 fj2 (2 * mult * g)
      emitGramInner fi1 fi2 ci mult rest st

def emitGramCols (mult : Int) : List (Nat × Nat × List Int) → Acc → Acc
  | [], st => st
  | (fi1, fi2, ci) :: rest, st =>
      let g := dotList ci ci
      let st := if g == 0 then st else addMono st fi1 fi2 fi1 fi2 (mult * g)
      let st := emitGramInner fi1 fi2 ci mult rest st
      emitGramCols mult rest st

/-- Column-transposed `2*(C_ab - M_ab)` emitter (`colsA` length `K_cov`, `colsB` length `K_cov`). -/
def emitCabCC (m : Nat) (cm : List Int) (mult : Int) : Nat → List (List Int) → Acc → Acc
  | _, [], st => st
  | n, cn :: rest, st =>
      let g := dotList cm cn
      let st := if g == 0 then st else
        let s := 2 * mult * g
        let st := addMono st 0 0 0 (fc false (n - m)) s
        let st := addMono st 0 0 0 (fc false (m + n)) s
        addMono st 0 0 (fc false m) (fc false n) (-2 * s)
      emitCabCC m cm mult (n + 1) rest st

def emitCabSS (m : Nat) (cm : List Int) (mult : Int) : Nat → List (List Int) → Acc → Acc
  | _, [], st => st
  | n, cn :: rest, st =>
      let g := dotList cm cn
      let st := if g == 0 then st else
        let s := 2 * mult * g
        let st := addMono st 0 0 0 (fc false (n - m)) s
        let st := addMono st 0 0 0 (fc false (m + n)) (-s)
        addMono st 0 0 (fc true m) (fc true n) (-2 * s)
      emitCabSS m cm mult (n + 1) rest st

def emitCabCS (m : Nat) (cm : List Int) (mult : Int) : Nat → List (List Int) → Acc → Acc
  | _, [], st => st
  | n, cn :: rest, st =>
      let g := dotList cm cn
      let st := if g == 0 then st else
        let s := 2 * mult * g
        let st := addMono st 0 0 0 (fc true (m + n)) s
        let st := addMono st 0 0 (fc false m) (fc true n) (-2 * s)
        if n > m then addMono st 0 0 0 (fc true (n - m)) s
        else if n < m then addMono st 0 0 0 (fc true (m - n)) (-s)
        else st
      emitCabCS m cm mult (n + 1) rest st

def emitCabALoop (colsB : List (List Int)) (mult : Int) : Nat → List (List Int) → Acc → Acc
  | _, [], st => st
  | m, cm :: rest, st =>
      let g := dotList cm cm
      let st := if g == 0 then st else
        let s := mult * g
        let st := addConst st s
        let st := addMono st 0 0 0 (fc false (2 * m)) s
        addMono st 0 0 (fc false m) (fc false m) (-2 * s)
      let st := emitCabCC m cm mult (m + 1) rest st
      let st := emitCabCS m cm mult 1 colsB st
      emitCabALoop colsB mult (m + 1) rest st

def emitCabBLoop (mult : Int) : Nat → List (List Int) → Acc → Acc
  | _, [], st => st
  | m, cm :: rest, st =>
      let g := dotList cm cm
      let st := if g == 0 then st else
        let s := mult * g
        let st := addConst st s
        let st := addMono st 0 0 0 (fc false (2 * m)) (-s)
        addMono st 0 0 (fc true m) (fc true m) (-2 * s)
      let st := emitCabSS m cm mult (m + 1) rest st
      emitCabBLoop mult (m + 1) rest st

def emitCabCols (mult : Int) (colsA colsB : List (List Int)) (st : Acc) : Acc :=
  let st := emitCabALoop colsB mult 1 colsA st
  emitCabBLoop mult 1 colsB st

/-- Column-transposed `matP_schur_k`: `cols` has entries `(fp, cCol, dCol)` (same length `rk`). -/
def emitMatPSchurInner (k fp : Nat) (cp dp : List Int) (mult : Int) :
    List (Nat × List Int × List Int) → Acc → Acc
  | [], st => st
  | (fq, cq, dq) :: rest, st =>
      let gcc := dotList cp cq
      let gdd := dotList dp dq
      let gcd := dotList cp dq + dotList cq dp
      let st := if gcc == 0 then st else addMono st 0 0 fp fq (2 * mult * gcc)
      let st := if gdd == 0 then st else addVMono st k fp fq (2 * mult * gdd)
      let st := if gcd == 0 then st else
        let ak := fc false k; let bk := fc true k
        let st := addMono st ak ak fp fq (2 * mult * gcd)
        addMono st bk bk fp fq (2 * mult * gcd)
      emitMatPSchurInner k fp cp dp mult rest st

def emitMatPSchurCols (k : Nat) (mult : Int) : List (Nat × List Int × List Int) → Acc → Acc
  | [], st => st
  | (fp, cp, dp) :: rest, st =>
      let gcc := dotList cp cp
      let gdd := dotList dp dp
      let gcd := dotList cp dp
      let st := if gcc == 0 then st else addMono st 0 0 fp fp (mult * gcc)
      let st := if gdd == 0 then st else addVMono st k fp fp (mult * gdd)
      let st := if gcd == 0 then st else
        let ak := fc false k; let bk := fc true k
        let st := addMono st ak ak fp fp (2 * mult * gcd)
        addMono st bk bk fp fp (2 * mult * gcd)
      let st := emitMatPSchurInner k fp cp dp mult rest st
      emitMatPSchurCols k mult rest st

/-- Column-transposed weighted Gram emitter: adds `mult * (∑_w wc * wf1 * wf2) * ∑_r (∑_i col_i[r] * fi)^2`. -/
def emitWGramInner (wTerms : List (Nat × Nat × Int)) (fi : Nat) (ci : List Int) (mult : Int) :
    List (Nat × List Int) → Acc → Acc
  | [], st => st
  | (fj, cj) :: rest, st =>
      let g := dotList ci cj
      let st := if g == 0 then st else addMonoTerms st fi fj (2 * mult * g) wTerms
      emitWGramInner wTerms fi ci mult rest st

def emitWGramCols (wTerms : List (Nat × Nat × Int)) (mult : Int) :
    List (Nat × List Int) → Acc → Acc
  | [], st => st
  | (fi, ci) :: rest, st =>
      let g := dotList ci ci
      let st := if g == 0 then st else addMonoTerms st fi fi (mult * g) wTerms
      let st := emitWGramInner wTerms fi ci mult rest st
      emitWGramCols wTerms mult rest st

/-- Column-transposed `matP_bound`: `(44 - 200 * sum_{k=1}^K |f_k|^4) * (sum c_p v_p)^2`. -/
def addMatPBoundPair (K fp fq : Nat) (s : Int) (st : Acc) : Acc :=
  let rec go : Nat → Acc → Acc
    | 0, st => st
    | k + 1, st => go k (addVMono st (k + 1) fp fq (-200 * s))
  go K (addMono st 0 0 fp fq (44 * s))

def emitMatPBoundInner (K fp : Nat) (cp : List Int) (mult : Int) :
    List (Nat × List Int) → Acc → Acc
  | [], st => st
  | (fq, cq) :: rest, st =>
      let g := dotList cp cq
      let st := if g == 0 then st else addMatPBoundPair K fp fq (2 * mult * g) st
      emitMatPBoundInner K fp cp mult rest st

def emitMatPBoundCols (K : Nat) (mult : Int) : List (Nat × List Int) → Acc → Acc
  | [], st => st
  | (fp, cp) :: rest, st =>
      let g := dotList cp cp
      let st := if g == 0 then st else addMatPBoundPair K fp fp (mult * g) st
      let st := emitMatPBoundInner K fp cp mult rest st
      emitMatPBoundCols K mult rest st

def emitCrossTerms (st : Acc) (v : Int) (ts1 ts2 : List (Nat × Nat × Int)) : Acc :=
  ts1.foldl (fun st (a1, a2, c1) =>
    ts2.foldl (fun st (b1, b2, c2) => addMono st a1 a2 b1 b2 (v * c1 * c2)) st) st

def emitToep2DLag (st : Acc) (blk1 blk2 : Nat) (d1 d2 : Int) (rr ri mult : Int) : Acc :=
  if rr == 0 && ri == 0 then st
  else
    let isZero := d1 == 0 && d2 == 0
    let scD := if isZero then mult else 2 * mult
    let (r1, i1) := blkTerms1D blk1 d1
    let (r2, i2) := blkTerms1D blk2 d2
    let st := if rr == 0 then st else
      let v := scD * rr
      emitCrossTerms (emitCrossTerms st v r1 r2) (-v) i1 i2
    if isZero || ri == 0 then st
    else
      let v := -scD * ri
      emitCrossTerms (emitCrossTerms st v r1 i2) v i1 r2

end C1aLower.A1.M345
