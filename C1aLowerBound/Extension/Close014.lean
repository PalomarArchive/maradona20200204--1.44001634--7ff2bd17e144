module
public import C1aLowerBound.Extension.Upper014
public import C1aLowerBound.Extension.Wide014
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data014
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-275550697348315443016051130847600) (6200*2129374596812616868712735511200+3844*7953208337466859225694654953600+2400*69903944316899590000000000000000+1500*2185291536812000000000000000000+10000*565256804036000000000000000000) ((346913225295055895325435484528)+(7061781171612264317710)+(2007202542501769932296)+(1052505226805135172780)+(47499795634159254062322)+(1760073827012556541574)+(533511471827188147977614)+(14698079675385408633878)+(3890845603506978917325)+(1966220620083167866080)) (6530375868230415)
theorem table : C1aLower.A1.Perturb.upper14 = 308917237640539895495639728 ∧
    C1aLower.A1.Perturb.threshold14 = budget*50000000 - 6530375868230415*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*308917237640539895495639728 + (LSCALE:ℤ)*6530375868230415) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf014.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf014_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide014.paid hΩ
  have hg : (200:ℝ)*817*(10^8*308917237640539895495639728 + (LSCALE:ℝ)*6530375868230415) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data014
