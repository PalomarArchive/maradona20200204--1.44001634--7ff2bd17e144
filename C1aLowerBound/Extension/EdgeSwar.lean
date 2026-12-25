module
public import C1aLowerBound.Extension.EdgePoly

@[expose] public section

/- Kronecker packing after Pavel Akhtyamov, M345SwarSound.lean.
   The endpoint polynomials require wider lanes than B96. Here we compare
   signed evaluations, bounding the absolute mass of BOTH lists to prevent
   a carry from making two different coefficient sequences look equal. -/
namespace C1aLower.A1.M345.Edge
namespace CellSWAR

def pack (B : Int) : P → Int
  | [] => 0
  | c :: cs => c + B * pack B cs

def mass : P → Int
  | [] => 0
  | c :: cs => |c| + mass cs

lemma mass_nn (p : P) : 0 ≤ mass p := by
  induction p with
  | nil => exact le_rfl
  | cons c cs ih => exact add_nonneg (abs_nonneg c) ih

lemma mass_add (p q : P) : mass (addP p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => simp [addP,mass]
  | cons c cs ih =>
    cases q with
    | nil => simp [addP,mass]
    | cons e es =>
      simp only [addP,mass]
      linarith only [abs_add_le c e, ih es]

lemma mass_scale (c : Int) (p : P) : mass (scale c p) = |c| * mass p := by
  unfold scale
  induction p <;> simp_all [mass,abs_mul,mul_add]

lemma mass_prod (p q : P) : mass (prod p q) ≤ mass p * mass q := by
  induction p with
  | nil => simp [prod,mass]
  | cons c cs ih =>
    rw [prod]
    apply (mass_add _ _).trans
    simp only [mass_scale,mass,abs_zero,zero_add,add_mul]
    exact add_le_add le_rfl ih

lemma pack_add (B : Int) (p q : P) :
    pack B (addP p q) = pack B p + pack B q := by
  induction p generalizing q with
  | nil => simp [addP,pack]
  | cons c cs ih => cases q <;> simp [addP,pack,ih] <;> ring

lemma pack_scale (B c : Int) (p : P) :
    pack B (scale c p) = c * pack B p := by
  unfold scale
  induction p <;> simp_all [pack] <;> ring

lemma pack_prod (B : Int) (p q : P) :
    pack B (prod p q) = pack B p * pack B q := by
  induction p <;> simp_all [prod,pack_add,pack_scale,pack] <;> ring

-- A single pair of packed integers replaces two lists at each Horner step.
def run (A D : Int) : P → Int × Int
  | [] => (0,1)
  | c :: cs =>
    let r := run A D cs
    let w := D * r.2
    (c * w + A * r.1, w)

lemma pack_hom (B a b d : Int) (p : P) :
    pack B (hom a b d p).1 = (run (a+B*b) (d+B*d) p).1 ∧
    pack B (hom a b d p).2 = (run (a+B*b) (d+B*d) p).2 := by
  induction p with
  | nil => simp [hom,pack,run]
  | cons c cs ih =>
    simp only [hom,run,pack_add,pack_scale,pack_prod,pack,mul_zero,add_zero,
      ih.1,ih.2,and_self]

lemma bound_hom (a b d : Nat) (p : P) :
    mass (hom a b d p).1 ≤ (run ((a:Int)+b) ((d:Int)+d) (p.map abs)).1 ∧
    mass (hom a b d p).2 ≤ (run ((a:Int)+b) ((d:Int)+d) (p.map abs)).2 := by
  induction p with
  | nil => simp [hom,mass,run]
  | cons c cs ih =>
    have hw := (mass_prod [(d:Int),d] (hom a b d cs).2).trans
      (mul_le_mul_of_nonneg_left ih.2 (mass_nn _))
    have hu := (mass_prod [(a:Int),b] (hom a b d cs).1).trans
      (mul_le_mul_of_nonneg_left ih.1 (mass_nn _))
    simp only [mass,abs_of_nonneg (Int.natCast_nonneg _),add_zero] at hw hu
    simp only [hom,List.map_cons,run]
    constructor
    · apply (mass_add _ _).trans
      rw [mass_scale]
      exact add_le_add (mul_le_mul_of_nonneg_left hw (abs_nonneg _)) hu
    · exact hw

-- Zero padding is harmless. Equal packed values force equal low lanes,
-- then cancellation reduces the problem to the remaining lanes.
lemma split_lane {B c e u v : Int} (h : c+B*u = e+B*v)
    (hb : |c| + |e| < B) : c = e ∧ u = v := by
  have he : B * (u-v) = e-c := by linear_combination h
  have hp : 0 < B := lt_of_le_of_lt (add_nonneg (abs_nonneg _) (abs_nonneg _)) hb
  have huv : u = v := by
    by_contra hn
    have ht : 1 ≤ |u-v| := by
      have := abs_pos.mpr (sub_ne_zero.mpr hn)
      omega
    have hl : B ≤ |e-c| := by
      rw [← he, abs_mul, abs_of_pos hp]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht hp.le
    have hh : |e-c| ≤ |e| + |c| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le e (-c)
    linarith only [hl,hh,hb]
  rw [huv] at h
  exact ⟨add_right_cancel h, huv⟩

def positive (p : P) := p.all (fun c => decide (0 ≤ c))

lemma transfer {B : Int} (p q : P) (h : pack B p = pack B q)
    (hb : mass p + mass q < B) (hq : positive q = true) : positive p = true := by
  induction p generalizing q with
  | nil => rfl
  | cons c cs ih =>
    have step (e : Int) (es : P) (he : pack B (c::cs) = pack B (e::es))
        (hm : mass (c::cs) + mass (e::es) < B)
        (hn : positive (e::es) = true) : positive (c::cs) = true := by
      simp only [mass] at hm
      obtain ⟨hc,ht⟩ := split_lane (B:=B) (c:=c) (e:=e)
        (u:=pack B cs) (v:=pack B es) he
        (by linarith only [hm,mass_nn cs,mass_nn es])
      have hl : mass cs + mass es < B := by
        linarith only [hm,abs_nonneg c,abs_nonneg e]
      simp only [positive,List.all_cons,Bool.and_eq_true] at hn ⊢
      rw [hc]
      exact ⟨hn.1,ih es ht hl hn.2⟩
    cases q with
    | cons e es => exact step e es h hb hq
    | nil =>
      apply step 0 []
      · simpa [pack] using h
      · simpa [mass] using hb
      · rfl

theorem certified (p q : P) (a b d : Nat) (B : Int)
    (hb : (run ((a:Int)+b) ((d:Int)+d) (p.map abs)).1 + mass q < B)
    (hp : (run (a+B*b) (d+B*d) p).1 = pack B q)
    (hq : positive q = true) : good p a b d = true := by
  exact transfer (B:=B) (hom a b d p).1 q ((pack_hom B a b d p).1.trans hp)
    (lt_of_le_of_lt (add_le_add (bound_hom a b d p).1 le_rfl) hb) hq

end CellSWAR
end C1aLower.A1.M345.Edge
