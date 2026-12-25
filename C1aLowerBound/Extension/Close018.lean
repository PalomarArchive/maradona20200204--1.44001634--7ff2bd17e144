module
public import C1aLowerBound.Extension.Upper018
public import C1aLowerBound.Extension.Wide018
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data018
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-237900130169675052574630932160800) (6200*1331129740215870096740827618400+3844*4034426916381978312501137815200+2400*71171447596229970000000000000000+1500*884635474678000000000000000000+10000*216069573068000000000000000000) ((113047791544578544274489195108)+(1467994516385234683790)+(422790918189065476380)+(223265265866003650680)+(43809608032861699887317892)+(620131944882801841171)+(125280431002835839481733)+(3446657660089382372930)+(885124743708450962745)+(443139298641175429150)) (1408813627655626)
theorem table : C1aLower.A1.Perturb.upper18 = 85119511229225766623397176 ∧
    C1aLower.A1.Perturb.threshold18 = budget*50000000 - 1408813627655626*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*85119511229225766623397176 + (LSCALE:ℤ)*1408813627655626) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf018.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf018_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide018.paid hΩ
  have hg : (200:ℝ)*817*(10^8*85119511229225766623397176 + (LSCALE:ℝ)*1408813627655626) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data018
