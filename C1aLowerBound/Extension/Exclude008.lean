module
public import C1aLowerBound.Extension.EdgeFold
public import C1aLowerBound.Extension.Analytic008

@[expose] public section

open C1aLower.A1.M345 C1aLower.A1.M345.Edge C1aLower.A1.Cert1440 C1aLower.A1.SineSDPMath
namespace Data008
theorem gain_eq : totalGain Leaf008.eps = gain := by decide +kernel
theorem exclude {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000) (hb : Leaf008.bb.holdsB D) : False := by
  obtain ⟨st,hs,hlt⟩ := endpoint_gap hΩ hb
  have h := gain_bound hΩ hs
  rw [gain_eq] at h
  exact (not_lt_of_ge h) hlt
#check @exclude
#print axioms exclude
end Data008
