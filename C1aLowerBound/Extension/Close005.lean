module
public import C1aLowerBound.Extension.Upper005
public import C1aLowerBound.Extension.Wide005
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data005
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-247017134942325078591404508660800) (6200*1325315347877049299586449436800+3844*21983719731659510314875256887800+2400*87443305354682700000000000000000+1500*1034359087714000000000000000000+10000*330184671564000000000000000000) ((352717287040476274912611939136)+(8117345500766671473080)+(2298151064334337271920)+(1203481170300328754400)+(42509259355575901427226)+(1870446356277446509980)+(429638852922126680478906)+(16348939956945894819564)+(4328392367208541500540)+(2195028404261807775310)) (2951671078346663)
theorem table : C1aLower.A1.Perturb.upper5 = 246538688287474588642000062 ∧
    C1aLower.A1.Perturb.threshold5 = budget*50000000 - 2951671078346663*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*246538688287474588642000062 + (LSCALE:ℤ)*2951671078346663) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf005.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf005_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide005.paid hΩ
  have hg : (200:ℝ)*817*(10^8*246538688287474588642000062 + (LSCALE:ℝ)*2951671078346663) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data005
