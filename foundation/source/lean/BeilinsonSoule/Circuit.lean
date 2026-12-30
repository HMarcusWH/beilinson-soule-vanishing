module

public import BeilinsonSoule.CircuitTable
public import BeilinsonSoule.BarChains
public import Mathlib.Data.Fintype.BigOperators

/-!
Cochains on the forty-vertex triangle complex in CUBIC-CIRCUITS §3.
We compute the full obstruction for an arbitrary abelian coefficient
group. No division is used. A cochain is evaluated only on edge
indices below 540. The first 39 edges form a rooted tree.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Circuit

variable {G : Type*} [AddCommGroup G]

def rel (f : ℕ → G) (i : ℕ) := f (x i) + f (y i) - f (z i)
def Closed (f : ℕ → G) := ∀ i < 1080, rel f i = 0
def grad (p : ℕ → G) (e : ℕ) := p (dst e) - p (src e)
def Exact (f : ℕ → G) := ∃ p : ℕ → G, ∀ e < 540, f e = grad p e

theorem grad_rel (p : ℕ → G) (i : ℕ) (hi : i < 1080) :
    rel (grad p) i = 0 := by
  obtain ⟨_, _, _, h₁, h₂, h₃⟩ := incidence ⟨i, hi⟩
  change src (x i) = src (z i) at h₁
  change dst (x i) = src (y i) at h₂
  change dst (y i) = dst (z i) at h₃
  simp only [rel, grad, h₁, h₂, h₃]
  abel

def path (f : ℕ → G) (v : ℕ) :=
  if v = 0 then 0 else if v ≤ 27 then f (v-1)
  else if v ≤ 35 then f 0 + f (v-1) else f 1 + f (v-1)

def reduced (f : ℕ → G) (e : ℕ) := f e - grad (path f) e

theorem tree_zero (f : ℕ → G) (e : ℕ) (he : e < 39) : reduced f e = 0 := by
  obtain ⟨h, r, _⟩ := tree ⟨e, he⟩
  change dst e = e+1 at h
  change src e = (if e < 27 then 0 else if e < 35 then 1 else 2) at r
  by_cases a : e < 27
  · have u : e + 1 ≤ 27 := a
    simp [reduced, grad, h, r, path, a, u]
  have u : ¬ e + 1 ≤ 27 := by omega
  by_cases b : e < 35
  · have v : e + 1 ≤ 35 := b
    simp [reduced, grad, h, r, path, a, u, b, v]
  have v : ¬ e + 1 ≤ 35 := by omega
  simp [reduced, grad, h, r, path, a, u, b, v]

theorem path_of_exact (f : ℕ → G) (p : ℕ → G) (h : ∀ e < 39, f e = grad p e)
    (v : ℕ) (hv : v < 40) : path f v = p v - p 0 := by
  cases v with
  | zero => simp [path]
  | succ e =>
    obtain ⟨a, b, _⟩ := tree ⟨e, by omega⟩
    change dst e = e + 1 at a
    change src e = (if e < 27 then 0 else if e < 35 then 1 else 2) at b
    have e₀ : f 0 = p 1 - p 0 := h 0 (by decide)
    have e₁ : f 1 = p 2 - p 0 := h 1 (by decide)
    simp only [path, Nat.succ_ne_zero, ite_false,
      Nat.succ_sub_one, e₀, e₁, h e (by omega), grad, a, b]
    split_ifs with h₁ h₂ h₃ h₄ <;> first | omega | abel

theorem rel_reduced (f : ℕ → G) (i : ℕ) (hi : i < 1080) :
    rel (reduced f) i = rel f i := by
  have h := grad_rel (path f) i hi
  calc
    _ = rel f i - rel (grad (path f)) i := by unfold rel reduced; abel
    _ = _ := by rw [h, sub_zero]

def values (f : ℕ → G) (j : Fin 7) := reduced f (39+j.val)

def model (a : Fin 7 → G) (e : ℕ) := ∑ j : Fin 7, coeff e j • a j

theorem rel_model (a : Fin 7 → G) (i : ℕ) :
    rel (model a) i = ∑ j : Fin 7, residue i j • a j := by
  simp only [rel, model, residue, sub_smul, add_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

theorem model_tree (a : Fin 7 → G) (e : ℕ) (he : e < 39) : model a e = 0 := by
  have h : ∀ j, coeff e j = 0 := (tree ⟨e, he⟩).2.2
  simp [model, h]

theorem model_seeds (a : Fin 7 → G) (i : Fin 7) : model a (39+i.val) = a i := by
  simp [model, seeds, ite_smul]

theorem model_step (a : Fin 7 → G) (i : ℕ) (hi : i < 494) :
    rel (model a) i = 0 := by
  have h : ∀ j, residue i j = 0 := freeSteps ⟨i, hi⟩
  simp [rel_model, h]

theorem model_twice (a : Fin 7 → G) (i : Fin 7) :
    rel (model a) (494+i.val) = (2 : ℤ) • a i := by
  simp [rel_model, twiceSteps, ite_smul]

theorem model_closed (a : Fin 7 → G) (ha : ∀ j, (2 : ℤ) • a j = 0) :
    Closed (model a) := by
  intro i hi
  rw [rel_model]
  apply Finset.sum_eq_zero
  intro j _
  have h : residue i j % 2 = 0 := evenSteps ⟨i, hi⟩ j
  obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero h
  rw [hv, mul_comm, mul_smul, ha, smul_zero]

theorem compare (u v : ℕ → G) (start : ∀ i < 46, u i = v i)
    (step : ∀ i < 494, rel u i = rel v i) (e : ℕ) (he : e < 540) : u e = v e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases small : e < 46
    · exact start e small
    let i := e - 46
    have hi : i < 494 := by unfold i; omega
    have hh : Pivot i (46+i) := order ⟨i, hi⟩
    rw [show 46+i = e by unfold i; omega] at hh
    have h := step i hi
    unfold rel at h
    rcases hh with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [a, ih _ b (by omega), ih _ c (by omega)] at h
      exact add_right_cancel (sub_left_inj.mp h)
    · rw [a, ih _ b (by omega), ih _ c (by omega)] at h
      exact add_left_cancel (sub_left_inj.mp h)
    · rw [a, ih _ b (by omega), ih _ c (by omega)] at h
      exact sub_right_inj.mp h

theorem form (f : ℕ → G) (hf : Closed f) (e : ℕ) (he : e < 540) :
    reduced f e = model (values f) e := by
  apply compare _ _ _ _ e he
  · intro i hi
    by_cases h : i < 39
    · rw [tree_zero f i h, model_tree _ i h]
    let j : Fin 7 := ⟨i-39, by omega⟩
    have hx : 39+j.val = i := by unfold j; simp only; omega
    rw [← hx, model_seeds]; rfl
  · intro i hi
    rw [rel_reduced f i (by omega), hf i (by omega), model_step _ i hi]

theorem torsion (f : ℕ → G) (hf : Closed f) (j : Fin 7) :
    (2 : ℤ) • values f j = 0 := by
  let i := 494 + j.val
  have hi : i < 1080 := by unfold i; omega
  have hx : x i < 540 ∧ y i < 540 ∧ z i < 540 := by
    obtain ⟨h₁, h₂, h₃, _⟩ := incidence ⟨i, hi⟩
    exact ⟨h₁, h₂, h₃⟩
  have h : rel (reduced f) i = 0 := by rw [rel_reduced _ i hi, hf i hi]
  unfold rel at h
  rw [form f hf _ hx.1, form f hf _ hx.2.1, form f hf _ hx.2.2] at h
  exact (model_twice (values f) j).symm.trans h

theorem read (a : Fin 7 → G) : values (model a) = a := by
  funext j
  have hp := path_of_exact (model a) (fun _ => 0)
    (by intro i hi; simp [grad, model_tree a i hi])
  obtain ⟨u, v⟩ := bounds ⟨39+j.val, by omega⟩
  exact (by
    unfold values reduced grad
    rw [hp _ v, hp _ u, model_seeds]
    simp)

theorem exact_iff (f : ℕ → G) (hf : Closed f) : Exact f ↔ ∀ j, values f j = 0 := by
  constructor
  · rintro ⟨p, hp⟩ j
    have h := path_of_exact f p (fun e he => hp e (by omega))
    obtain ⟨u, v⟩ := bounds ⟨39+j.val, by omega⟩
    unfold values reduced
    rw [hp _ (by omega)]
    unfold grad
    rw [h _ v, h _ u]
    abel
  · intro h
    refine ⟨path f, fun e he => sub_eq_zero.mp ?_⟩
    change reduced f e = 0
    rw [form f hf e he]
    simp [model, h]

theorem exact_of_two (inj : ∀ a : G, (2 : ℤ) • a = 0 → a = 0)
    (f : ℕ → G) (hf : Closed f) : Exact f :=
  (exact_iff f hf).mpr (fun j => inj _ (torsion f hf j))

end BeilinsonSoule.Circuit
