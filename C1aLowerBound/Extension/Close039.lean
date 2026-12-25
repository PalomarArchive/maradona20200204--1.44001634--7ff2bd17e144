module
public import C1aLowerBound.Extension.Upper039
public import C1aLowerBound.Extension.Wide039
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data039
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-34722426762983640946319445811400) (6200*4544960228380386219456093530400+3844*6506955324290479721983065243400+2400*15177238532117690000000000000000+1500*1546455363510000000000000000000+10000*537668747822000000000000000000) ((188908807372501980095275233624)+(6436565746987273731400)+(1832449537644145791916)+(961148100932866331520)+(4503403983258756178560)+(61264513589350618902635143416)+(2413475857608049097468)+(483051057851934093356046)+(13563090752315954816692)+(3586534048459628810565)+(1812171563589099194300)) (8405886960390569)
theorem table : C1aLower.A1.Perturb.upper39 = 228666322927220336997193042 ∧
    C1aLower.A1.Perturb.threshold39 = budget*50000000 - 8405886960390569*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*228666322927220336997193042 + (LSCALE:ℤ)*8405886960390569) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf039.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf039_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide039.paid hΩ
  have hg : (200:ℝ)*817*(10^8*228666322927220336997193042 + (LSCALE:ℝ)*8405886960390569) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data039
