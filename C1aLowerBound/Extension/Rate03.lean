module
public import C1aLowerBound.Extension.EdgeBound

@[expose] public section

open C1aLower.A1.M345
namespace C1aLower.A1.M345.Edge
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
theorem rate3 : Cap epSpec3 531130882154968 := by
  apply plain_cap _ _ epSpec3_ok (by decide) (by decide)
  rw [show epSpec3.m = 204 by rfl]
  norm_num
#print axioms rate3
end C1aLower.A1.M345.Edge
