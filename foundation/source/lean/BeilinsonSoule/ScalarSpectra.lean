module

public import BeilinsonSoule.HankelMinimal
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

/-!
Scalar replacement of a list of simultaneous three-face spectra.
The group law on eigenvalues is written additively.  No pairing between
the spectra is required.  The sole compatibility is equality of their
signed sums (the determinant equation).  The output works simultaneously
for every odd test on each of the three marginals.
-/

@[expose] public section

namespace BeilinsonSoule.Spectra

variable {G S V : Type*} [AddCommGroup G] [AddCommGroup V]

abbrev Row (G : Type*) := G × G × G

def gap (r : Row G) := r.1 - r.2.1 + r.2.2

def total (L : List (Row G)) := (L.map gap).sum

def output (v : Fin 3 → G → V) (r : Row G) :=
  v 0 r.1 + v 1 r.2.1 + v 2 r.2.2

def OddTest (v : Fin 3 → G → V) : Prop := ∀ i g, v i (-g) = -v i g

def tri (x z : G) : Row G := (x, x+z, z)

theorem tri_gap (x z : G) : gap (tri x z) = 0 := by
  unfold tri gap
  dsimp
  abel

def residual (r s : Row G) : Row G :=
  (-(s.2.1-s.2.2), -(r.1+r.2.2), -(r.2.1-s.1))

def part₁ (r : Row G) := tri r.1 r.2.2
def part₂ (r s : Row G) := tri s.1 (r.2.1-s.1)
def part₃ (s : Row G) := tri (s.2.1-s.2.2) s.2.2

theorem residual_gap (r s : Row G) : gap (residual r s) = gap r + gap s := by
  simp only [gap, residual]
  abel

theorem identity (r s : Row G) (v : Fin 3 → G → V) (h : OddTest v) :
    output v (part₁ r) + (output v (part₂ r s) + (output v (part₃ s) +
        output v (residual r s))) = output v r + output v s := by
  unfold OddTest at h
  simp only [part₁, part₂, part₃, output, tri, residual, h,
    sub_add_cancel, add_sub_cancel]
  abel

theorem replace_nonempty (d : ℕ) (L : List (Row G)) (len : L.length = d+1)
    (det : total L = 0) :
    ∃ B : List (Row G), B.length = 3*d+1 ∧ (∀ b ∈ B, gap b = 0) ∧
      ∀ (v : Fin 3 → G → V), OddTest v →
        (B.map (output v)).sum = (L.map (output v)).sum := by
  induction d generalizing L with
  | zero =>
    rcases L with _ | ⟨r, _ | ⟨s,t⟩⟩
    · simp at len
    · exact ⟨[r], rfl, by simpa [total] using det, fun _ _ => rfl⟩
    · simp at len
  | succ d ih =>
    rcases L with _ | ⟨r, _ | ⟨s,t⟩⟩
    · simp at len
    · simp at len
    have e : total (residual r s :: t) = 0 := by
      simpa only [total, List.map_cons, List.sum_cons, residual_gap, add_assoc] using det
    obtain ⟨C,cl,cg,cs⟩ := ih (residual r s :: t) (by simpa using len) e
    refine ⟨part₁ r :: part₂ r s :: part₃ s :: C, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simp only [List.forall_mem_cons]
      exact ⟨tri_gap .., tri_gap .., tri_gap .., cg⟩
    · intro v hv
      simp only [List.map_cons, List.sum_cons, cs v hv]
      have a := congrArg (· + (t.map (output v)).sum) (identity r s v hv)
      simpa only [add_assoc] using a

theorem one (L : List (Row G)) (det : total L = 0) :
    ∃ B : List (Row G), B.length ≤ L.length ^ 2 ∧ (∀ b ∈ B, gap b = 0) ∧
      ∀ (v : Fin 3 → G → V), OddTest v →
        (B.map (output v)).sum = (L.map (output v)).sum := by
  cases h : L.length with
  | zero =>
    have e : L = [] := List.length_eq_zero_iff.mp h
    exact ⟨[], le_refl _, by simp, fun _ _ => by rw [e]⟩
  | succ d =>
    obtain ⟨B,hb,bg,bs⟩ := replace_nonempty (V := V) d L h det
    refine ⟨B, ?_, bg, bs⟩
    rw [hb]
    have k : d ≤ d*d := Nat.le_mul_self _
    nlinarith

def cost (L : List (S × List (Row G))) :=
  (L.map fun p => p.2.length ^ 2).sum

def score (v : S → Fin 3 → G → V) (p : S × List (Row G)) :=
  (p.2.map (output (v p.1))).sum

theorem scalar (L : List (S × List (Row G)))
    (det : ∀ p ∈ L, total p.2 = 0) :
    ∃ B : List (S × Row G), B.length ≤ cost L ∧ (∀ b ∈ B, gap b.2 = 0) ∧
      ∀ (v : S → Fin 3 → G → V), (∀ s, OddTest (v s)) →
        (B.map fun p => output (v p.1) p.2).sum = (L.map (score v)).sum := by
  induction L with
  | nil => exact ⟨[], by simp [cost], by simp, fun _ _ => rfl⟩
  | cons p L ih =>
    obtain ⟨B,bl,bg,bs⟩ := one (V := V) p.2 (det p (by simp))
    obtain ⟨C,cl,cg,cs⟩ := ih (fun q h => det q (by simp [h]))
    refine ⟨B.map (Prod.mk p.1) ++ C, ?_, ?_, ?_⟩
    · simpa only [cost, List.length_append, List.length_map, List.map_cons,
        List.sum_cons] using Nat.add_le_add bl cl
    · simp only [List.forall_mem_append, List.forall_mem_map]
      exact ⟨bg,cg⟩
    · intro v hv
      rw [List.map_append, List.sum_append, List.map_map, List.map_cons, List.sum_cons,
        cs v hv]
      exact congrArg (· + (L.map (score v)).sum) (bs (v p.1) (hv p.1))

end BeilinsonSoule.Spectra
