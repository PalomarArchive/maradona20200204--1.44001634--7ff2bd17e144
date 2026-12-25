module
public import C1aLowerBound.Extension.DirectBound
public import C1aLowerBound.Extension.Rapid

@[expose] public section

namespace C1aLower.A1.M345.Loss
open C1aLower.A1.SineSDPMath
def plain (bb : Box15) (c : M345Cert) := clean (rapid bb {c with gramCols := []} [])
lemma plain_eq (D : NormDensity) (bb : Box15) (c : M345Cert) :
    regularLoss D bb c = 200*increment*evalWTerms D (plain bb c) := by
  rw [regular_eq,plain,clean_eq,rapid_eq]
  simp only [quick,regularQ,shardQ,List.append_nil,ev_app,ev_flat,skip_w,skip_m]
variable {D : NormDensity} {bb : Box15}
lemma plain_bound (hΩ : D.Ω ≤ 72000817/50000000) (hb : bb.holdsB D)
    {c : M345Cert} {b : BucketsAcc} {q : Poly} (chk : checkPartEqB bb c b = true)
    (he : plain bb c = q) : Bound D b q := by
  have h := checkPartEqB_loss hΩ hb chk
  rw [plain_eq,he] at h
  exact h
def rootJoined (st : Acc) (bs : List BucketsAcc) (wide : BucketsAcc) (ep : Acc) : BucketsAcc :=
  let b := mergeBucketsAcc (st.1.toBuckets16,st.2) ([],0)
  mergeBucketsAcc (b.1.map (scalePairs BSCALE2),BSCALE2*b.2) (joined bs wide ep)
def rootBudget (bb : Box15) (c : M345Cert) (bs : List BucketsAcc) (wide : BucketsAcc)
    (eps : List (Nat × Nat)) (gain : Int) : Option Int := do
  let st ← runCertFast bb c
  let ep ← runEndpoints eps
  pure (-((chargeB (rootJoined st bs wide ep)+9999)/10000)+200*gain)
lemma root_eval (D : NormDensity) (st : Acc) (bs : List BucketsAcc) (wide : BucketsAcc) (ep : Acc) :
    evalBucketsAcc (varVal D) (rootJoined st bs wide ep) =
      10^8*evalAcc (varVal D) st +
      (evalAcc (varVal D) ep - 10^8*(bs.map (evalBucketsAcc (varVal D))).sum - evalBucketsAcc (varVal D) wide) := by
  rw [rootJoined,mergeBucketsAcc_eval,joined_eq]
  have h (b : BucketsAcc) :
      evalBucketsAcc (varVal D) (b.1.map (scalePairs BSCALE2),BSCALE2*b.2) =
        10^8 * evalBucketsAcc (varVal D) b := by
    simp only [evalBucketsAcc,evalBuckets_map_scale,Int.cast_mul,BSCALE2,Int.cast_ofNat]; ring
  rw [h,mergeBucketsAcc_eval]
  simp [evalBucketsAcc,evalBuckets,evalBuckets_toBuckets16,evalAcc]
theorem direct_gap (hΩ : D.Ω ≤ 72000817/50000000) (hb : bb.holdsB D)
    {c : M345Cert} {bs : List BucketsAcc} {w : BucketsAcc} {eps : List (Nat × Nat)}
    {gain budget u z : Int} {qr q : Poly} {t : Direct}
    (h0 : plain bb c = qr)
    (ho : (bs.map (evalBucketsAcc (varVal D))).sum ≤ 200*increment*evalWTerms D q)
    (hw : evalBucketsAcc (varVal D) w ≤ 200*Perturbed.unitCost*(z:ℝ))
    (hv : t.valid u) (he : testQ (qr ++ q) t = [])
    (hc : rootBudget bb c bs w eps gain = some budget)
    (hg : 200*817*(10^8*u + LSCALE*z) < 50000000*budget) :
    ∃ ep, runEndpoints eps = some ep ∧ evalAcc (varVal D) ep < 200*(gain:ℝ) := by
  have hu := direct_upper D t hΩ hv he
  rw [ev_app] at hu
  unfold rootBudget at hc
  cases hs : runCertFast bb c with
  | none => simp [hs] at hc
  | some st =>
    cases hp : runEndpoints eps with
    | none => simp [hs,hp] at hc
    | some ep =>
      simp [hs,hp] at hc
      refine ⟨ep,rfl,?_⟩
      have hr := (runCertFast_loss hΩ hb hs).2
      rw [plain_eq,h0] at hr
      have h := bucket_bound hΩ (rootJoined st bs w ep)
      rw [root_eval] at h
      have hz : chargeB (rootJoined st bs w ep) ≤ 10000*(200*gain-budget) := by omega
      have hd : (chargeB (rootJoined st bs w ep):ℝ) ≤ 10000*(200*(gain:ℝ)-budget) := by exact_mod_cast hz
      have hg' : (200:ℝ)*817*(10^8*u + (LSCALE:ℝ)*z) < 50000000*budget := by exact_mod_cast hg
      unfold increment at hr ho
      unfold Perturbed.unitCost at hw
      linarith only [hg',hd,hu,hr,h,ho,hw]
#print axioms direct_gap
end C1aLower.A1.M345.Loss
