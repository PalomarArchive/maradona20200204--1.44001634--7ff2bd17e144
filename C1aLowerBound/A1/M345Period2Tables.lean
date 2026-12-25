/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345Period2SampTbl0
public import C1aLowerBound.A1.M345Period2SampTbl1
public import C1aLowerBound.A1.M345Period2SampTbl2
public import C1aLowerBound.A1.M345Period2SampTbl3

@[expose] public section

namespace C1aLower.A1.M345

def p2SamplingTbl (j d : Nat) : Option (BucketsAcc × BucketsAcc × BucketsAcc) :=
  match j, d with
  | 0, 14 => some (unpackBuckets100 p2Samp_0_14.1, unpackBuckets100 p2Samp_0_14.2.1, unpackBuckets100 p2Samp_0_14.2.2)
  | 1, 14 => some (unpackBuckets100 p2Samp_1_14.1, unpackBuckets100 p2Samp_1_14.2.1, unpackBuckets100 p2Samp_1_14.2.2)
  | 2, 13 => some (unpackBuckets100 p2Samp_2_13.1, unpackBuckets100 p2Samp_2_13.2.1, unpackBuckets100 p2Samp_2_13.2.2)
  | 2, 14 => some (unpackBuckets100 p2Samp_2_14.1, unpackBuckets100 p2Samp_2_14.2.1, unpackBuckets100 p2Samp_2_14.2.2)
  | 3, 12 => some (unpackBuckets100 p2Samp_3_12.1, unpackBuckets100 p2Samp_3_12.2.1, unpackBuckets100 p2Samp_3_12.2.2)
  | 3, 13 => some (unpackBuckets100 p2Samp_3_13.1, unpackBuckets100 p2Samp_3_13.2.1, unpackBuckets100 p2Samp_3_13.2.2)
  | 3, 14 => some (unpackBuckets100 p2Samp_3_14.1, unpackBuckets100 p2Samp_3_14.2.1, unpackBuckets100 p2Samp_3_14.2.2)
  | 4, 11 => some (unpackBuckets100 p2Samp_4_11.1, unpackBuckets100 p2Samp_4_11.2.1, unpackBuckets100 p2Samp_4_11.2.2)
  | 4, 12 => some (unpackBuckets100 p2Samp_4_12.1, unpackBuckets100 p2Samp_4_12.2.1, unpackBuckets100 p2Samp_4_12.2.2)
  | 4, 13 => some (unpackBuckets100 p2Samp_4_13.1, unpackBuckets100 p2Samp_4_13.2.1, unpackBuckets100 p2Samp_4_13.2.2)
  | 4, 14 => some (unpackBuckets100 p2Samp_4_14.1, unpackBuckets100 p2Samp_4_14.2.1, unpackBuckets100 p2Samp_4_14.2.2)
  | 5, 10 => some (unpackBuckets100 p2Samp_5_10.1, unpackBuckets100 p2Samp_5_10.2.1, unpackBuckets100 p2Samp_5_10.2.2)
  | 5, 11 => some (unpackBuckets100 p2Samp_5_11.1, unpackBuckets100 p2Samp_5_11.2.1, unpackBuckets100 p2Samp_5_11.2.2)
  | 5, 12 => some (unpackBuckets100 p2Samp_5_12.1, unpackBuckets100 p2Samp_5_12.2.1, unpackBuckets100 p2Samp_5_12.2.2)
  | 5, 13 => some (unpackBuckets100 p2Samp_5_13.1, unpackBuckets100 p2Samp_5_13.2.1, unpackBuckets100 p2Samp_5_13.2.2)
  | 5, 14 => some (unpackBuckets100 p2Samp_5_14.1, unpackBuckets100 p2Samp_5_14.2.1, unpackBuckets100 p2Samp_5_14.2.2)
  | 6, 9 => some (unpackBuckets100 p2Samp_6_9.1, unpackBuckets100 p2Samp_6_9.2.1, unpackBuckets100 p2Samp_6_9.2.2)
  | 6, 10 => some (unpackBuckets100 p2Samp_6_10.1, unpackBuckets100 p2Samp_6_10.2.1, unpackBuckets100 p2Samp_6_10.2.2)
  | 6, 11 => some (unpackBuckets100 p2Samp_6_11.1, unpackBuckets100 p2Samp_6_11.2.1, unpackBuckets100 p2Samp_6_11.2.2)
  | 6, 12 => some (unpackBuckets100 p2Samp_6_12.1, unpackBuckets100 p2Samp_6_12.2.1, unpackBuckets100 p2Samp_6_12.2.2)
  | 6, 13 => some (unpackBuckets100 p2Samp_6_13.1, unpackBuckets100 p2Samp_6_13.2.1, unpackBuckets100 p2Samp_6_13.2.2)
  | 6, 14 => some (unpackBuckets100 p2Samp_6_14.1, unpackBuckets100 p2Samp_6_14.2.1, unpackBuckets100 p2Samp_6_14.2.2)
  | 7, 8 => some (unpackBuckets100 p2Samp_7_8.1, unpackBuckets100 p2Samp_7_8.2.1, unpackBuckets100 p2Samp_7_8.2.2)
  | 7, 9 => some (unpackBuckets100 p2Samp_7_9.1, unpackBuckets100 p2Samp_7_9.2.1, unpackBuckets100 p2Samp_7_9.2.2)
  | 7, 10 => some (unpackBuckets100 p2Samp_7_10.1, unpackBuckets100 p2Samp_7_10.2.1, unpackBuckets100 p2Samp_7_10.2.2)
  | 7, 11 => some (unpackBuckets100 p2Samp_7_11.1, unpackBuckets100 p2Samp_7_11.2.1, unpackBuckets100 p2Samp_7_11.2.2)
  | 7, 12 => some (unpackBuckets100 p2Samp_7_12.1, unpackBuckets100 p2Samp_7_12.2.1, unpackBuckets100 p2Samp_7_12.2.2)
  | 7, 13 => some (unpackBuckets100 p2Samp_7_13.1, unpackBuckets100 p2Samp_7_13.2.1, unpackBuckets100 p2Samp_7_13.2.2)
  | 7, 14 => some (unpackBuckets100 p2Samp_7_14.1, unpackBuckets100 p2Samp_7_14.2.1, unpackBuckets100 p2Samp_7_14.2.2)
  | 8, 7 => some (unpackBuckets100 p2Samp_8_7.1, unpackBuckets100 p2Samp_8_7.2.1, unpackBuckets100 p2Samp_8_7.2.2)
  | 8, 8 => some (unpackBuckets100 p2Samp_8_8.1, unpackBuckets100 p2Samp_8_8.2.1, unpackBuckets100 p2Samp_8_8.2.2)
  | 8, 9 => some (unpackBuckets100 p2Samp_8_9.1, unpackBuckets100 p2Samp_8_9.2.1, unpackBuckets100 p2Samp_8_9.2.2)
  | 8, 10 => some (unpackBuckets100 p2Samp_8_10.1, unpackBuckets100 p2Samp_8_10.2.1, unpackBuckets100 p2Samp_8_10.2.2)
  | 8, 11 => some (unpackBuckets100 p2Samp_8_11.1, unpackBuckets100 p2Samp_8_11.2.1, unpackBuckets100 p2Samp_8_11.2.2)
  | 8, 12 => some (unpackBuckets100 p2Samp_8_12.1, unpackBuckets100 p2Samp_8_12.2.1, unpackBuckets100 p2Samp_8_12.2.2)
  | 8, 13 => some (unpackBuckets100 p2Samp_8_13.1, unpackBuckets100 p2Samp_8_13.2.1, unpackBuckets100 p2Samp_8_13.2.2)
  | 9, 6 => some (unpackBuckets100 p2Samp_9_6.1, unpackBuckets100 p2Samp_9_6.2.1, unpackBuckets100 p2Samp_9_6.2.2)
  | 9, 7 => some (unpackBuckets100 p2Samp_9_7.1, unpackBuckets100 p2Samp_9_7.2.1, unpackBuckets100 p2Samp_9_7.2.2)
  | 9, 8 => some (unpackBuckets100 p2Samp_9_8.1, unpackBuckets100 p2Samp_9_8.2.1, unpackBuckets100 p2Samp_9_8.2.2)
  | 9, 9 => some (unpackBuckets100 p2Samp_9_9.1, unpackBuckets100 p2Samp_9_9.2.1, unpackBuckets100 p2Samp_9_9.2.2)
  | 9, 10 => some (unpackBuckets100 p2Samp_9_10.1, unpackBuckets100 p2Samp_9_10.2.1, unpackBuckets100 p2Samp_9_10.2.2)
  | 9, 11 => some (unpackBuckets100 p2Samp_9_11.1, unpackBuckets100 p2Samp_9_11.2.1, unpackBuckets100 p2Samp_9_11.2.2)
  | 9, 12 => some (unpackBuckets100 p2Samp_9_12.1, unpackBuckets100 p2Samp_9_12.2.1, unpackBuckets100 p2Samp_9_12.2.2)
  | _, _ => none

end C1aLower.A1.M345
