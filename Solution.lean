module

public import C1aLowerBound

@[expose] public section

namespace Constant1a

/-- The exact lower bound for the continuous optimization constant 1a. -/
theorem erdos840_lower_bound :
    (144001634 / 100000000 : ℝ) ≤ Constant1a.C1a :=
  Constant1a.c1a_ge_144001634_div_100000000

end Constant1a
