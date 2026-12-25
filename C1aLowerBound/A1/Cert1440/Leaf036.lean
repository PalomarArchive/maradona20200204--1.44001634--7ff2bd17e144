/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf036_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf036

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 400, 10000, -10000, 250, -10000, 900, 200, 10000, -10000, 10000, -10000, 10000, -10000, -1150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 122786453491983040), (1, 9033999912), (2, 4248734452), (3, 3205245709), (9, 50326944712), (10, 8381874600), (4, 9582844078359858), (5, 10876759192), (6, 4388278035), (7, 3185193984)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf036_P2B.neg)) [unpackBuckets160 Leaf036_P0.neg, unpackBuckets160 Leaf036_P1.neg, unpackBuckets160 Leaf036_P2.neg, unpackBuckets160 Leaf036_P3.neg, unpackBuckets160 Leaf036_P4.neg, unpackBuckets160 Leaf036_P5.neg, unpackBuckets160 Leaf036_P6.neg, unpackBuckets160 Leaf036_P7.neg, unpackBuckets160 Leaf036_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf036
