module
public import C1aLowerBound.Extension.EdgeBound

@[expose] public section

open C1aLower.A1.M345
namespace C1aLower.A1.M345.Edge
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
theorem rate1 : Cap epSpec1 739900530833373 := by
  apply plain_cap _ _ epSpec1_ok (by decide) (by decide)
  rw [show epSpec1.m = 105 by rfl]
  norm_num
#print axioms rate1
end C1aLower.A1.M345.Edge
