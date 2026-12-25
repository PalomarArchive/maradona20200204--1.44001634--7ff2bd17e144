/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf009_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf009

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -10000, -1050, -10000, 10000, -10000, 10000, -10000, -500, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 115066392005009184), (1, 6189875456), (2, 2911716583), (3, 2195178735), (9, 9872133419), (10, 3387698448), (4, 9506126582748866), (5, 6807146532), (6, 2843810822), (7, 2091811044)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf009_P2B.neg)) [unpackBuckets160 Leaf009_P0.neg, unpackBuckets160 Leaf009_P1.neg, unpackBuckets160 Leaf009_P2.neg, unpackBuckets160 Leaf009_P3.neg, unpackBuckets160 Leaf009_P4.neg, unpackBuckets160 Leaf009_P5.neg, unpackBuckets160 Leaf009_P6.neg, unpackBuckets160 Leaf009_P7.neg, unpackBuckets160 Leaf009_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf009
