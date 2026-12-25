/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf040_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf040

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, 700, 10000, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, -50⟩
def eps : List (Nat × Nat) := [(0, 473326360590421888), (1, 44788030225), (2, 20719684122), (3, 15490130951), (9, 84314669899), (10, 25382001721), (4, 2499305547909), (5, 47206992597), (6, 20067807061), (7, 14722371598)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf040_P2B.neg)) [unpackBuckets160 Leaf040_P0.neg, unpackBuckets160 Leaf040_P1.neg, unpackBuckets160 Leaf040_P2.neg, unpackBuckets160 Leaf040_P3.neg, unpackBuckets160 Leaf040_P4.neg, unpackBuckets160 Leaf040_P5.neg, unpackBuckets160 Leaf040_P6.neg, unpackBuckets160 Leaf040_P7.neg, unpackBuckets160 Leaf040_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf040
