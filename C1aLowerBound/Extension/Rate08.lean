module
public import C1aLowerBound.Extension.EdgeBound

@[expose] public section

open C1aLower.A1.M345
namespace C1aLower.A1.M345.Edge
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
theorem rate8 : Cap epSpec8 502431735719815 := by
  apply plain_cap _ _ epSpec8_ok (by decide) (by decide)
  rw [show epSpec8.m = 228 by rfl]
  norm_num
#print axioms rate8
end C1aLower.A1.M345.Edge
