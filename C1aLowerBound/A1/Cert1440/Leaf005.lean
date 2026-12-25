/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf005_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf005

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -10000, -500, 0, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 93767722907929664), (1, 7659611636), (2, 3528846020), (3, 2637484440), (9, 17689516959), (10, 4902410460), (4, 76965967026), (5, 7063956594), (6, 3129357612), (7, 2334456401)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf005_P2B.neg)) [unpackBuckets160 Leaf005_P0.neg, unpackBuckets160 Leaf005_P1.neg, unpackBuckets160 Leaf005_P2.neg, unpackBuckets160 Leaf005_P3.neg, unpackBuckets160 Leaf005_P4.neg, unpackBuckets160 Leaf005_P5.neg, unpackBuckets160 Leaf005_P6.neg, unpackBuckets160 Leaf005_P7.neg, unpackBuckets160 Leaf005_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf005
