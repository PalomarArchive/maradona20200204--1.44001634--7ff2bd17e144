module
public import C1aLowerBound.Extension.EdgeBound

@[expose] public section

open C1aLower.A1.M345
namespace C1aLower.A1.M345.Edge
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
theorem rate2 : Cap epSpec2 613172756932544 := by
  apply plain_cap _ _ epSpec2_ok (by decide) (by decide)
  rw [show epSpec2.m = 153 by rfl]
  norm_num
#print axioms rate2
end C1aLower.A1.M345.Edge
