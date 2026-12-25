/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf042_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf042

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, -10000, 10000, 0, 10000, -10000, 10000, -10000, 150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 524881088941889856), (1, 30380618540), (2, 14085063045), (3, 10547901514), (9, 208766512253), (10, 28546435747), (4, 4057520110757), (5, 34438671193), (6, 14214408102), (7, 10326065377)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf042_P2B.neg)) [unpackBuckets160 Leaf042_P0.neg, unpackBuckets160 Leaf042_P1.neg, unpackBuckets160 Leaf042_P2.neg, unpackBuckets160 Leaf042_P3.neg, unpackBuckets160 Leaf042_P4.neg, unpackBuckets160 Leaf042_P5.neg, unpackBuckets160 Leaf042_P6.neg, unpackBuckets160 Leaf042_P7.neg, unpackBuckets160 Leaf042_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf042
