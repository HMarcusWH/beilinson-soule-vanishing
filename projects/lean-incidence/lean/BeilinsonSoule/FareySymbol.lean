module

public import BeilinsonSoule.FareyDescent

/-!
The signed pre-Bloch symbol as a finite vector. For an involution
with one fixed position the five terms reduce to the two children
at x and -x, counted twice, minus the entry at the square.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Farey

open Finset IntermediateField Polynomial

variable {F : Type*} [Field F]

def point (x : F) : F →₀ ℚ := Finsupp.single x 1

def oriented (x : F) := point x - point x⁻¹

def symbol (x : F) := oriented x - oriented (1-x) + oriented (1-x⁻¹)

theorem oriented_inv (x : F) : oriented x⁻¹ = -oriented x := by
  simp [oriented]

theorem symbol_inv (x : F) : symbol x⁻¹ = -symbol x := by
  simp only [symbol,oriented_inv,inv_inv]
  abel

theorem symbol_sub (x : F) (z : x ≠ 0) (o : x ≠ 1) :
    symbol (1-x) = -symbol x := by
  have e : 1-(1-x)⁻¹ = (1-x⁻¹)⁻¹ := by
    have a : 1-x ≠ 0 := sub_ne_zero.mpr o.symm
    rw [show 1-x⁻¹ = (x-1)/x by field_simp,inv_div]
    field_simp [sub_ne_zero.mpr o]
    ring
  simp only [symbol,e,oriented_inv,sub_sub_cancel]
  abel

def row (x : F) := (2 : ℚ) • (symbol x + symbol (-x)) - symbol (x^2)

theorem neg (x : F) : row (-x) = row x := by
  simp only [row,neg_neg,neg_sq,add_comm (symbol (-x)) (symbol x)]

theorem inv (x : F) : row x⁻¹ = -row x := by
  simp only [row,inv_pow,← inv_neg,symbol_inv,← neg_add,smul_neg]
  abel

theorem boundary (x : F) (z : x ≠ 0) (o : x ≠ 1) :
    symbol x - symbol x⁻¹ + symbol (x⁻¹/x)
      - symbol (x⁻¹*(1-x)/(x*(1-x⁻¹))) + symbol ((1-x)/(1-x⁻¹)) = row x := by
  have t : 1-x⁻¹ ≠ 0 := by simp [sub_ne_zero, o]
  have u : x⁻¹/x = (x^2)⁻¹ := by field_simp
  have v : (1-x)/(1-x⁻¹) = -x := by
    rw [div_eq_iff t]
    field_simp
    ring
  have w : x⁻¹*(1-x)/(x*(1-x⁻¹)) = (-x)⁻¹ := by
    rw [div_eq_iff (mul_ne_zero z t)]
    field_simp
    ring
  rw [row,u,v,w,symbol_inv,symbol_inv,symbol_inv]
  module

variable [CharZero F]

theorem lower_support {x y : F} (h : symbol (x^2) (-y) ≠ 0) :
    sub y ≤ sub (x^2) := by
  apply sub_le
  let L := sub (x^2)
  have he (z : F) (hz : z ∈ L) (n : y ∉ L) : point z (-y) = 0 := by
    have e : z ≠ -y := fun e => n (by simpa [e] using hz)
    simp [point,e]
  by_contra hn
  have hz : x^2 ∈ L := mem _
  have f (z : F) (h : z ∈ L) : oriented z (-y) = 0 := by
    simp only [oriented,Finsupp.sub_apply,he _ h hn,he _ (inv_mem h) hn,sub_self]
  apply h
  simp only [symbol,Finsupp.sub_apply,Finsupp.add_apply,f _ hz,f _ (sub_mem (one_mem L) hz),
    f _ (sub_mem (one_mem L) (inv_mem hz)),sub_self,add_zero]

open scoped Classical

def cluster (x : F) : Finset F := {x,-x,x⁻¹,-x⁻¹}

omit [CharZero F] in
theorem mem_cluster (x y : F) :
    y ∈ cluster x ↔ y=x ∨ y= -x ∨ y=x⁻¹ ∨ y= -x⁻¹ := by simp [cluster]

omit [CharZero F] in
theorem self (x : F) : x ∈ cluster x := (mem_cluster ..).mpr (Or.inl rfl)

omit [CharZero F] in
theorem cluster_eq {x y : F} (h : y ∈ cluster x) : cluster y = cluster x := by
  ext u
  rcases (mem_cluster x y).mp h with rfl|rfl|rfl|rfl <;>
    simp only [mem_cluster,inv_neg,inv_inv,neg_neg] <;> tauto

theorem trans_cluster {x y : F} (h : y ∈ cluster x) (t : Transcendental ℚ x) :
    Transcendental ℚ y := by
  have n {u : F} (a : Transcendental ℚ u) : Transcendental ℚ (-u) :=
    fun e => a (by simpa using e.neg)
  have i {u : F} (a : Transcendental ℚ u) : Transcendental ℚ u⁻¹ :=
    fun e => a (by simpa using e.inv)
  rcases (mem_cluster ..).mp h with rfl|rfl|rfl|rfl
  · exact t
  · exact n t
  · exact i t
  · exact n (i t)

structure Window (s : Finset F) : Prop where
  good : ∀ x ∈ s, Transcendental ℚ x
  full : ∀ x ∈ s, cluster x ⊆ s

theorem Window.remaining {s : Finset F} (h : Window s) (x : F) : Window (s \ cluster x) := by
  constructor
  · exact fun y hy => h.good y (mem_sdiff.mp hy).1
  · intro y hy z hz
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨h.full y a hz,fun e => b ?_⟩
    rw [← cluster_eq e,cluster_eq hz]
    exact self y

theorem Window.readRow {s : Finset F} (h : Window s) {x : F} (_hx : x ∈ s)
    (m : ∀ y ∈ s, ¬Above x y) {t : F} (ht : t ∈ s) :
    row t (-x) = 2 * (oriented t (-x) + oriented (-t) (-x)) := by
  have off : symbol (t^2) (-x) = 0 := by
    by_contra e
    exact m t ht (Or.inl (lt_of_le_of_lt (lower_support e) (sub_sq t (h.good t ht))))
  have g : x+1 ∉ s := fun e => m _ e (Or.inr (.single (Or.inl rfl)))
  have f : x⁻¹+1 ∉ s := fun e => m _ e (Or.inr (.single (Or.inr rfl)))
  have opp (u : F) (hu : u ∈ s) : oriented (1-u) (-x) = 0 := by
    have e : 1-u ≠ -x := by
      intro q
      apply g
      rwa [show x+1 = u by linear_combination q]
    have r : (1-u)⁻¹ ≠ -x := by
      intro q
      apply f
      have a : 1-u = -x⁻¹ := by simpa using congrArg Inv.inv q
      rwa [show x⁻¹+1 = u by linear_combination a]
    simp [oriented,point,e,r]
  have calcSym (u : F) (hu : u ∈ s) : symbol u (-x) = oriented u (-x) := by
    have ui : u⁻¹ ∈ s := h.full u hu (by simp [cluster])
    simp [symbol,opp u hu,opp _ ui]
  have tneg : -t ∈ s := h.full t ht (by simp [cluster])
  simp [row,off,calcSym t ht,calcSym _ tneg,mul_add]

theorem Window.pivot {s : Finset F} (h : Window s) {x : F} (hx : x ∈ s)
    (m : ∀ y ∈ s, ¬Above x y) :
    row x (-x) = 2 ∧ ∀ t ∈ s \ cluster x, row t (-x) = 0 := by
  constructor
  · have o : x ≠ -x := by
      intro k
      exact (h.good x hx).ne_zero (by linear_combination k / 2)
    have i : x⁻¹ ≠ -x := by
      intro k
      have e : x^2 = -1 := by
        have u := inv_mul_cancel₀ (h.good x hx).ne_zero
        rw [k] at u
        linear_combination -u
      exact (h.good x hx).pow (by decide : 0 < 2) (by rw [e]; exact isAlgebraic_one.neg)
    have j : x⁻¹ ≠ x := by
      intro k
      have e : x^2 = 1 := by
        have u := inv_mul_cancel₀ (h.good x hx).ne_zero
        rw [k] at u
        exact (sq x).trans u
      exact (h.good x hx).pow (by decide : 0 < 2) (by rw [e]; exact isAlgebraic_one)
    rw [h.readRow hx m hx]
    simp [oriented,point,o,i,j]
  · intro t ht
    obtain ⟨a,b⟩ := mem_sdiff.mp ht
    simp only [mem_cluster,not_or] at b
    obtain ⟨h1,h2,h3,h4⟩ := b
    have h5 : t⁻¹ ≠ x := fun e => h3 (by simpa using congrArg Inv.inv e)
    have h6 : t⁻¹ ≠ -x := fun e => h4 (by simpa using congrArg Inv.inv e)
    rw [h.readRow hx m a]
    simp [oriented,point,h1,h2,h5,h6]

end BeilinsonSoule.Farey
