module
public import C1aLowerBound.Extension.Upper010
public import C1aLowerBound.Extension.Wide010
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data010
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-783855342949752060916281078910200) (6200*3726008688754348537513755141600+3844*14474228343894959581270085477800+2400*274669394975759280000000000000000+1500*3644728214828000000000000000000+10000*489855679538000000000000000000) ((1700310452634779757121279321664)+(13450929353051647165870)+(3827989284918447837812)+(2005903424524810694100)+(46290843456324509307456)+(2510397536545189585503)+(1228690346488904360510120)+(30943516984231424068444)+(7809019351408593139920)+(3895041644920867741820)) (787128238921026)
theorem table : C1aLower.A1.Perturb.upper10 = 1592306716350756543929434170 ∧
    C1aLower.A1.Perturb.threshold10 = budget*50000000 - 787128238921026*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*1592306716350756543929434170 + (LSCALE:ℤ)*787128238921026) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf010.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf010_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide010.paid hΩ
  have hg : (200:ℝ)*817*(10^8*1592306716350756543929434170 + (LSCALE:ℝ)*787128238921026) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data010
