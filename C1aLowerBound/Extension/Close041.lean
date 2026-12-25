module
public import C1aLowerBound.Extension.Upper041
public import C1aLowerBound.Extension.Wide041
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data041
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-737699459070323614846103403442200) (6200*4633288441713626698454003991600+3844*9120953703207447456381379167200+2400*25807899338438850000000000000000+1500*2849022405796000000000000000000+10000*762165598688000000000000000000) ((1267590119470160646287007261504)+(32799603035980193301350)+(9310144181013471059096)+(4874890616289942248160)+(24879884395268235742000)+(170293573103902975642923028800)+(12575341622282698186719)+(2907570284448821730112072)+(71718395929690822629214)+(18558864787320065682180)+(9309244687473589509300)) (12944221100479250)
theorem table : C1aLower.A1.Perturb.upper41 = 788643463724151844103873930 ∧
    C1aLower.A1.Perturb.threshold41 = budget*50000000 - 12944221100479250*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*788643463724151844103873930 + (LSCALE:ℤ)*12944221100479250) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf041.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf041_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide041.paid hΩ
  have hg : (200:ℝ)*817*(10^8*788643463724151844103873930 + (LSCALE:ℝ)*12944221100479250) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data041
