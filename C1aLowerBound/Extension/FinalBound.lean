/-
Copyright 2026 Pavel Akhtyamov. Apache-2.0.
Adapted from the normalized-density reduction in M345Bridge.lean at 484d092.
-/
module
public import C1aLowerBound.Extension.GlobalTree

@[expose] public section

namespace Constant1a
open C1aLower C1aLower.A1.SineSDPMath

theorem c1a_ge_144001634_div_100000000 :
    (144001634 / 100000000 : ℝ) ≤ Constant1a.C1a :=
  C1a_ge_of_normalized_bound (by norm_num) fun h hm h0 hsupp hl2 hint h1 Ω hΩ =>
    normDensity_of_normalized (by norm_num) (fun D => by
      by_contra hlt
      push Not at hlt
      exact C1aLower.A1.Cert1440.refute_144001634 D (by linarith only [hlt]))
      hm h0 hsupp hl2 hint h1 hΩ

end Constant1a

example : (72000817 / 50000000 : ℝ) ≤ Constant1a.C1a := by
  rw [show (72000817 / 50000000 : ℝ) = 144001634 / 100000000 by norm_num]
  exact Constant1a.c1a_ge_144001634_div_100000000

#check @Constant1a.c1a_ge_144001634_div_100000000
#print axioms Constant1a.c1a_ge_144001634_div_100000000
