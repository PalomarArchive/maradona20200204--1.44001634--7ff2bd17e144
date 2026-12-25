module
public import C1aLowerBound.Extension.Cuts
public import C1aLowerBound.Extension.MatrixQ
public import C1aLowerBound.Extension.WeightSound

@[expose] public section

namespace C1aLower.A1.M345.Loss
open Finset C1aLower.A1.SineSDPMath
structure Direct where
  n : Nat
  c : Int
  d : List Nat
  r : List Int
  i : List Int
  slack : List (Nat × Vec)
  da : Nat
  db : Nat
def dx (j : Nat) := facIndex (j+1)
def dy (j : Nat) := facIndex (21+(j+1))
def sx (t : Direct) (j : Nat) : Vec := [(dx j,100),(0,if j=0 then -(t.n:ℤ) else 0)]
def sy (j : Nat) : Vec := [(dy j,100)]
def Direct.a (t : Direct) (j : Nat) := t.d.getD j 0
def Direct.b (t : Direct) (j : Nat) := t.r.getD j 0
def Direct.f (t : Direct) (j : Nat) := t.i.getD j 0
def Direct.e (t : Direct) : Nat := t.n * (t.n-38)
def Direct.A (t : Direct) : Nat := ∑ j ∈ range 21, (t.a j)^2
def Direct.B (t : Direct) : Int := ∑ j ∈ range 21, ((t.b j)^2 + (t.f j)^2)
def Direct.valid (t : Direct) (u : Int) : Prop :=
  38 ≤ t.n ∧ t.A*221 ≤ 1000*t.da^2 ∧ t.B*(21550+(t.e:Int)) ≤ (t.db:Int)^2 ∧
    20000*t.c + 10000*(t.da:Int) + (t.a 0:Int)*t.e + 200*t.db ≤ 200000000*u
instance (t : Direct) (u : Int) : Decidable (t.valid u) := by unfold Direct.valid; infer_instance
noncomputable section
variable (D : NormDensity) (t : Direct)
def energy (j : Nat) := aMom D.h (j+1)^2 + bMom D.h (j+1)^2
def X (j : Nat) := lin D (sx t j)
def Y (j : Nat) := lin D (sy j)
def mass (j : Nat) := X D t j ^ 2 + Y D j ^ 2
lemma shift_pair (hΩ : D.Ω ≤ 72000817/50000000) (hn : 38 ≤ t.n) (j : Nat) (hj : j ∈ range 21) :
    mass D t j ≤ 10000 * energy D j + if j = 0 then (t.e:ℝ) else 0 := by
  have hj' := mem_range.mp hj
  simp only [mass,X,Y,sx,sy,lin,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    dx,dy,idx_a D (j+1) (by omega) (by omega),idx_b D (j+1) (by omega),facVal_zero,energy]
  by_cases h : j=0
  · subst j
    have h2 := small_fac hΩ 2 (by decide)
    rw [show 2 = facIndex 2 by decide,idx_a D 2 (by decide) (by decide)] at h2
    have h1 : 19/100 ≤ aMom D.h 1 := by linarith [first_cut D,(abs_le.mp h2).1]
    simp [Direct.e,Nat.cast_sub hn]
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) t.n)]
  · simp [h]; exact le_of_eq (by ring)
lemma energy_bound (hΩ : D.Ω ≤ 72000817/50000000) :
    (∑ j ∈ range 21, energy D j ^ 2) ≤ 221/1000 ∧
    (∑ j ∈ range 21, energy D j) ≤ 2155/1000 := by
  have hp : -(100*(817/50000000:ℝ)) ≤ 44-200*∑ j ∈ range 21, energy D j ^ 2 :=
    C1aLower.A1.Perturb.parseval_loss D hΩ 21
  have ht : ∑ j ∈ range 21, energy D j ≤ ∑ j ∈ range 21, (5*energy D j^2 + 1/20) := by
    exact sum_le_sum fun j _ => by nlinarith [sq_nonneg (energy D j - 1/10)]
  conv_rhs at ht => rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  constructor <;> linarith
lemma mass_bound21 (hΩ : D.Ω ≤ 72000817/50000000) (hn : 38 ≤ t.n) :
    (∑ j ∈ range 21, mass D t j) ≤ 21550 + (t.e:ℝ) := by
  have h := sum_le_sum (s := range 21) (shift_pair D t hΩ hn)
  rw [sum_add_distrib,← mul_sum] at h
  simp only [sum_ite_eq',mem_range,show 0 < 21 by decide,↓reduceIte] at h
  linarith [(energy_bound D hΩ).2]
lemma diag_direct {u : Int} (hv : t.valid u) (hΩ : D.Ω ≤ 72000817/50000000) :
    (∑ j ∈ range 21, (t.a j:ℝ)*mass D t j) ≤ 10000*t.da + (t.a 0:ℝ)*t.e := by
  have h : (∑ j ∈ range 21, (t.a j:ℝ)*energy D j)^2 ≤ (t.da:ℝ)^2 := by
    apply (sum_mul_sq_le_sq_mul_sq _ (fun j => (t.a j:ℝ)) (energy D)).trans
    apply (mul_le_mul_of_nonneg_left (energy_bound D hΩ).1 (by positivity)).trans
    have hn : (∑ j ∈ range 21, (t.a j:ℝ)^2)*221 ≤ 1000*(t.da:ℝ)^2 := by
      exact_mod_cast hv.2.1
    linarith
  have hl : (∑ j ∈ range 21, (t.a j:ℝ)*energy D j) ≤ t.da := by
    nlinarith [Nat.cast_nonneg (α := ℝ) t.da]
  have hs := sum_le_sum (s := range 21) fun j hj =>
    mul_le_mul_of_nonneg_left (shift_pair D t hΩ hv.1 j hj) (Nat.cast_nonneg (α := ℝ) (t.a j))
  apply hs.trans
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_range,show 0 < 21 by decide,↓reduceIte]
  simp_rw [mul_left_comm _ (10000:ℝ),← Finset.mul_sum]
  linarith
lemma lin_direct {u : Int} (hv : t.valid u) (hΩ : D.Ω ≤ 72000817/50000000) :
    (∑ j ∈ range 21, ((t.b j:ℝ)*X D t j + (t.f j:ℝ)*Y D j)) ≤ (t.db:ℝ) := by
  let b := fun j => (t.b j:ℝ)
  let f := fun j => (t.f j:ℝ)
  let s := range 21
  have h1 := sum_mul_sq_le_sq_mul_sq s b (X D t)
  have h2 := sum_mul_sq_le_sq_mul_sq s f (Y D)
  have h3 : ((∑ j ∈ s, b j * X D t j) + ∑ j ∈ s, f j * Y D j)^2 ≤
      ((∑ j ∈ s, b j^2) + ∑ j ∈ s, f j^2) * ∑ j ∈ s, mass D t j := by
    simp only [mass,sum_add_distrib]
    have hl : 0 ≤ (∑ j ∈ s, b j^2)*(∑ j ∈ s, Y D j^2) + (∑ j ∈ s, f j^2)*(∑ j ∈ s, X D t j^2) := by positivity
    generalize (∑ j ∈ s, b j * X D t j) = p, (∑ j ∈ s, f j * Y D j) = q,
      (∑ j ∈ s, b j^2) = a, (∑ j ∈ s, f j^2) = c, (∑ j ∈ s, X D t j ^ 2) = x,
      (∑ j ∈ s, Y D j ^ 2) = y at *
    have hr := mul_le_mul h1 h2 (sq_nonneg q) ((sq_nonneg p).trans h1)
    have hh : (2*p*q)^2 ≤ (a*y+c*x)^2 := by nlinarith only [hr,sq_nonneg (a*y-c*x)]
    have hh' : 2*p*q ≤ a*y+c*x := by nlinarith only [hh,hl]
    linarith only [h1,h2,hh']
  have h4 : ((∑ j ∈ s, b j^2) + ∑ j ∈ s, f j^2) * (21550+(t.e:ℝ)) ≤ (t.db:ℝ)^2 := by
    rw [← sum_add_distrib]
    unfold b f s
    exact_mod_cast hv.2.2.1
  have ht := h3.trans ((mul_le_mul_of_nonneg_left (mass_bound21 D t hΩ hv.1) (by positivity)).trans h4)
  rw [sum_add_distrib]
  unfold s b f at ht
  nlinarith [Nat.cast_nonneg (α := ℝ) t.db]
#print axioms mass_bound21
end
end C1aLower.A1.M345.Loss
