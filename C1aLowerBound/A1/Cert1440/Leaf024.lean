/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf024_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf024

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -1050, 10000, -10000, -400, -1050, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 49823452092825920), (1, 10296770416), (2, 4811211107), (3, 3609327674), (4, 158408517415236416), (5, 11294847713), (6, 4676618015), (7, 3420574934)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf024_P2B.neg)) [unpackBuckets160 Leaf024_P0.neg, unpackBuckets160 Leaf024_P1.neg, unpackBuckets160 Leaf024_P2.neg, unpackBuckets160 Leaf024_P3.neg, unpackBuckets160 Leaf024_P4.neg, unpackBuckets160 Leaf024_P5.neg, unpackBuckets160 Leaf024_P6.neg, unpackBuckets160 Leaf024_P7.neg, unpackBuckets160 Leaf024_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf024
