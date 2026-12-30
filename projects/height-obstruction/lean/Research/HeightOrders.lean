module

public import Research.HeightMinors
public import Mathlib.Data.Int.WithZero

/-! Logarithmic orders at an arbitrary discrete place. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open WithZero

namespace BeilinsonSoule.Height

variable {F : Type*} [Field F]

def Bounded (v : Valuation F ℤᵐ⁰) (x : Col F) : Prop := ∀ i, v (x i) ≤ 1

structure LocalOrder (v : Valuation F ℤᵐ⁰) (D : Frame F) (π x : F) (n : ℤ) : Prop where
  size : v x = exp (-n)
  log : Bounded v (fun i => logcol D x i - (n : F) * logcol D π i)

structure Chart (v : Valuation F ℤᵐ⁰) (D : Frame F) (π : F) : Prop where
  six : v (6 : F) = 1
  param : v π = exp (-1 : ℤ)
  der : ∀ i, v (D i π) ≤ 1
  decompose : ∀ x : F, x ≠ 0 → ∃ n : ℤ, LocalOrder v D π x n

variable {v : Valuation F ℤᵐ⁰} {D : Frame F} {π x y : F} {n m : ℤ}

theorem LocalOrder.ne (h : LocalOrder v D π x n) : x ≠ 0 := by
  intro e
  have a := h.size
  rw [e,v.map_zero] at a
  exact exp_pos.ne' a.symm

theorem LocalOrder.zero (hx : v x = 1) (hd : ∀ i, v (D i x) ≤ 1) :
    LocalOrder v D π x 0 := by
  constructor
  · simpa using hx
  intro i
  simp only [Int.cast_zero, zero_mul, sub_zero, logcol, dl, v.map_div, hx, div_one]
  exact hd i

theorem LocalOrder.param (hπ : v π = exp (-1 : ℤ)) : LocalOrder v D π π 1 := by
  constructor
  · exact hπ
  intro i
  simp

theorem LocalOrder.mul (hx : LocalOrder v D π x n) (hy : LocalOrder v D π y m) :
    LocalOrder v D π (x*y) (n+m) := by
  constructor
  · rw [v.map_mul,hx.size,hy.size,← exp_add,neg_add]
  intro i
  have e : logcol D (x*y) i - ((n+m : ℤ) : F) * logcol D π i =
      (logcol D x i - (n : F)*logcol D π i) + (logcol D y i - (m : F)*logcol D π i) := by
    unfold logcol
    rw [dl_mul _ _ _ hx.ne hy.ne, Int.cast_add]
    ring
  dsimp only
  rw [e]
  exact v.map_add_le (hx.log i) (hy.log i)

theorem LocalOrder.inv (hx : LocalOrder v D π x n) :
    LocalOrder v D π x⁻¹ (-n) := by
  constructor
  · rw [v.map_inv,hx.size,← exp_neg]
  intro i
  have e : logcol D x⁻¹ i - ((-n : ℤ) : F)*logcol D π i =
      -(logcol D x i - (n : F)*logcol D π i) := by
    unfold logcol
    rw [dl_inv, Int.cast_neg]
    ring
  dsimp only
  rw [e,v.map_neg]
  exact hx.log i

theorem LocalOrder.pow (hx : LocalOrder v D π x n) (k : ℕ) :
    LocalOrder v D π (x^k) (k*n) := by
  induction k with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact .zero v.map_one (by intro i;simp)
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hx

theorem Chart.unit (h : Chart v D π) (hx : v x = 1) : Bounded v (logcol D x) := by
  have x0 := v.pos_iff.mp (show 0 < v x by rw [hx];exact zero_lt_one)
  obtain ⟨k,hk⟩ := h.decompose x x0
  have ek : k = 0 := by
    have e := hk.size
    rw [hx] at e
    rw [← exp_zero (M:=ℤ), exp_inj] at e
    omega
  subst k
  intro i
  simpa using hk.log i

theorem Chart.nonunit (h : Chart v D π) (hx : x ≠ 0) (hs : v x < 1) :
    ∃ n : ℤ, 0 < n ∧ LocalOrder v D π x n := by
  obtain ⟨k,hk⟩ := h.decompose x hx
  refine ⟨k,?_,hk⟩
  rw [hk.size] at hs
  rw [← exp_zero (M:=ℤ),exp_lt_exp] at hs
  omega

theorem int_bound (v : Valuation F ℤᵐ⁰) (k : ℤ) : v (k : F) ≤ 1 := by
  have hn (a : ℕ) : v (a : F) ≤ 1 := by
    induction a with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact v.map_add_le ih v.map_one.le
  rcases Int.natAbs_eq k with e | e
  · rw [e,Int.cast_natCast]
    exact hn _
  · rw [e,Int.cast_neg,Int.cast_natCast,v.map_neg]
    exact hn _

theorem Chart.small (h : Chart v D π) (hs : v x < 1) : v (x/π) ≤ 1 := by
  by_cases e : x = 0
  · simp [e]
  obtain ⟨n,hn,hx⟩ := h.nonunit e hs
  rw [v.map_div,hx.size,h.param, div_le_iff₀ (by simp),one_mul]
  have en : -n ≤ -1 := by omega
  exact exp_le_exp.mpr en

theorem Chart.log_form (h : Chart v D π) (x : F) :
    ∃ (R : Col F) (a : F), Bounded v R ∧ v a ≤ 1 ∧
        logcol D x = fun i => R i + a*logcol D π i := by
  by_cases e : x = 0
  · exact ⟨fun _ => 0,0,by intro i;simp,by simp,by funext i;simp [e,logcol,dl]⟩
  obtain ⟨n,hn⟩ := h.decompose x e
  refine ⟨_,(n : F),hn.log,int_bound v n,?_⟩
  funext i
  exact (sub_add_cancel _ _).symm

end BeilinsonSoule.Height
