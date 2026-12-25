/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf002_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf002

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -10000, 10000, -10000, 0, -10000, 10000, -10000, 10000, -10000, -150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 83227176907295440), (1, 6239648979), (2, 2981519439), (3, 2268238030), (8, 13198807637), (9, 12010109063551438), (10, 7341742461), (4, 12243048445195720), (5, 6577213728), (6, 2839691560), (7, 2117777642)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf002_P2B.neg)) [unpackBuckets160 Leaf002_P0.neg, unpackBuckets160 Leaf002_P1.neg, unpackBuckets160 Leaf002_P2.neg, unpackBuckets160 Leaf002_P3.neg, unpackBuckets160 Leaf002_P4.neg, unpackBuckets160 Leaf002_P5.neg, unpackBuckets160 Leaf002_P6.neg, unpackBuckets160 Leaf002_P7.neg, unpackBuckets160 Leaf002_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf002
