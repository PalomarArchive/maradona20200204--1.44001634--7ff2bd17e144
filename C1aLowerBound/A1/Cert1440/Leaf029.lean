/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf029_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf029

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, -10000, 1000, -10000, 10000, 800, 10000, -10000, 10000, -1100, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 99547336058593712), (1, 3438337189), (2, 1617483197), (3, 1219963635), (9, 5817898472), (10, 1931707364), (4, 59325775356825584), (5, 3886239771), (6, 1606054233), (7, 1176339050)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf029_P2B.neg)) [unpackBuckets160 Leaf029_P0.neg, unpackBuckets160 Leaf029_P1.neg, unpackBuckets160 Leaf029_P2.neg, unpackBuckets160 Leaf029_P3.neg, unpackBuckets160 Leaf029_P4.neg, unpackBuckets160 Leaf029_P5.neg, unpackBuckets160 Leaf029_P6.neg, unpackBuckets160 Leaf029_P7.neg, unpackBuckets160 Leaf029_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf029
