module
public import C1aLowerBound.Extension.EdgeTrig

@[expose] public section

namespace C1aLower.A1.M345.Edge
open Real Finset
abbrev P := List Int
def addP : P → P → P
  | [],q => q
  | p,[] => p
  | x::p,y::q => (x+y)::addP p q
def scale (k : Int) (p : P) := p.map (k * ·)
def prod : P → P → P
  | [],_ => []
  | a::p,q => addP (scale a q) (0::prod p q)
def power : Nat → P → P
  | 0,p => p
  | n+1,p => let q := power n p; prod q q
noncomputable def ev (x : ℝ) : P → ℝ
  | [] => 0
  | c::cs => c + x * ev x cs
variable (x : ℝ)
@[simp] lemma eva (p q : P) : ev x (addP p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [ev,addP]
  | cons a p ih => cases q <;> simp [addP,ev,ih] <;> ring
@[simp] lemma evs (c : Int) (p : P) : ev x (scale c p) = c * ev x p := by
  unfold scale
  induction p <;> simp_all [ev] <;> ring
@[simp] lemma evp (p q : P) : ev x (prod p q) = ev x p * ev x q := by
  induction p <;> simp_all [prod,ev] <;> ring
lemma ev32 (p : P) : ev x (power 5 p) = (ev x p)^32 := by
  have h (n : Nat) : ev x (power n p) = (ev x p)^(2^n:Nat) := by
    induction n with
    | zero => simp [power]
    | succ n ih => rw [power,evp,ih,pow_succ,pow_mul,pow_two]
  exact h 5
def cheb : P → P → P → P
  | [],_,_ => []
  | c::cs,u,v => addP (scale c u) (cheb cs v (addP (0::scale 2 v) (scale (-1) u)))
noncomputable def signal (p : P) (k : Nat) (θ : ℝ) : ℝ :=
  ∑ j ∈ range p.length, (p.getD j 0:ℝ)*cos (((k+j:Nat):ℝ)*θ)
lemma cheb_eq (θ : ℝ) (p : P) (k : Nat) (u v : P)
    (hu : ev (cos θ) u = cos (k*θ)) (hv : ev (cos θ) v = cos (((k+1:Nat):ℝ)*θ)) :
    ev (cos θ) (cheb p u v) = signal p k θ := by
  induction p generalizing k u v with
  | nil => simp [cheb,signal,ev]
  | cons a p ih =>
    have hn : ev (cos θ) (addP (0::scale 2 v) (scale (-1) u)) = cos (((k+1+1:Nat):ℝ)*θ) := by
      rw [eva,ev,evs,evs,hu,hv]
      push_cast
      have h := cos_add (((k:ℝ)+1)*θ) θ
      have g := cos_sub (((k:ℝ)+1)*θ) θ
      rw [show ((k:ℝ)+1)*θ-θ = k*θ by ring] at g
      rw [show ((k:ℝ)+1+1)*θ = ((k:ℝ)+1)*θ+θ by ring]
      nlinarith
    rw [cheb,eva,evs,hu,ih _ _ _ hv hn]
    unfold signal
    rw [List.length_cons,sum_range_succ',add_comm]
    simp [List.getD,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
def diff (p : P) (v a : Int) :=
  addP (scale (1000*a) (power 5 [256000,-4*v,0,-v]))
    (scale (-1) (prod (cheb p [1] [0,1]) (power 5 [256000,4*v,0,v])))
def hom (a b d : Int) : P → P × P
  | [] => ([],[1])
  | c::p =>
    let (u,v) := hom a b d p
    let w := prod [d,d] v
    (addP (scale c w) (prod [a,b] u),w)
lemma hom_eq (a b d : Int) (p : P) (y : ℝ) (hy : 0 ≤ y) (hd : 0 < d)
    (h : (d:ℝ)*(1+y)*x = a+(b:ℝ)*y) :
    ev y (hom a b d p).1 = ev y (hom a b d p).2 * ev x p ∧ 0 < ev y (hom a b d p).2 := by
  induction p with
  | nil => simp [hom,ev]
  | cons c p ih =>
    simp only [hom,eva,evs,evp,ev,Int.cast_one,ih.1]
    constructor
    · linear_combination -ev y (hom a b d p).2 * ev x p * h
    · have := ih.2; positivity
def good (p : P) (a b d : Nat) := (hom a b d p).1.all (fun c => decide (0 ≤ c))
lemma cell (p : P) (a b d : Nat) (hd : 0 < d) (hl : (a:ℝ) ≤ d*x) (hr : (d:ℝ)*x < b)
    (hc : good p a b d = true) : 0 ≤ ev x p := by
  let y := (d*x-a)/(b-d*x)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)
  have h := hom_eq x a b d p y hy (by exact_mod_cast hd) (by
    push_cast
    have hy_eq : y * ((b : ℝ) - d*x) = d*x - a :=
      div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hr))
    linear_combination -hy_eq)
  have aux (q : P) (hq : q.all (fun c => decide (0 ≤ c)) = true) : 0 ≤ ev y q := by
    induction q with
    | nil => simp [ev]
    | cons c cs ih =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hq
      rw [ev]
      have hc0 : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hq.1
      exact add_nonneg hc0 (mul_nonneg hy (ih hq.2))
  have hh := aux _ hc
  rw [h.1] at hh
  exact nonneg_of_mul_nonneg_right hh h.2
end C1aLower.A1.M345.Edge
