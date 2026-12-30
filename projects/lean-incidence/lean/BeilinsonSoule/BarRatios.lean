module

public import BeilinsonSoule.BarSparse

/-!
For lifting cycles only a map on the finite set of ratios is required.
For projecting primitives we use a homomorphism, which may collapse letters.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar

open Finset

variable {I G H : Type*} [Group G] [Group H]

theorem norm_canon (w : List G) : norm (b (canon w)) = norm (b w) := by
  cases w with
  | nil => rfl
  | cons x v => rw [canon, ← trans_b, norm_trans]

theorem deg_canon {w : List G} (h : Degenerate w) : Degenerate (canon w) := by
  cases w with
  | nil => cases h
  | cons x v => exact deg_map _ h

theorem norm_after {f : G → H} {u : List G} {v : List H}
    (eq : (canon u).map f = canon v) :
    norm (push f (norm (b u))) = norm (b v) := by
  rw [norm_b u]
  split
  · next du =>
    have e := deg_map f (deg_canon du)
    rw [eq] at e
    rw [map_zero, map_zero, ← norm_canon, norm_b, ite_eq_left e]
  · rw [push_b, eq, norm_canon]

theorem norm_hom (f : G →* H) (z : Chain G) :
    norm (push f (norm z)) = norm (push f z) := by
  refine on_words ((norm.comp (push f)).comp norm) (norm.comp (push f)) ?_ z
  intro w
  simp only [LinearMap.comp_apply, push_b]
  apply norm_after
  cases w with
  | nil => rfl
  | cons x v => simp [canon, List.map_map, Function.comp_def]

theorem solves_hom {N : ℕ} {z h : Chain G} (sol : Solves N z h) (f : G →* H) :
    Solves N (push f z) (push f h) := by
  refine ⟨len_push sol.1 _, ?_⟩
  rw [← push_d, ← norm_hom f (d h), sol.2, norm_hom]

def WithLetters (t : Finset I) (w : List I) := ∀ i ∈ w, i ∈ t

def Ratios (t : Finset I) (a : I → G) (c : I → H) (f : G → H) :=
  ∀ i ∈ t, ∀ j ∈ t, f ((a i)⁻¹*a j) = (c i)⁻¹*c j

theorem ratios_word {t : Finset I} {a : I → G} {c : I → H} {f : G → H}
    (r : Ratios t a c f) {w : List I} (h : WithLetters t w) :
    (canon (w.map a)).map f = canon (w.map c) := by
  cases w with
  | nil => rfl
  | cons i w =>
    have hi := h _ List.mem_cons_self
    rw [List.map_cons, List.map_cons, canon, canon, ← List.map_cons, ← List.map_cons]
    simp only [List.map_map]
    exact List.map_congr_left (fun j hj => r i hi j (h j hj))

theorem ratios_norm {t : Finset I} {a : I → G} {c : I → H} {f : G → H}
    (r : Ratios t a c f) {z : Chain I} (h : Over (WithLetters t) z) :
    norm (push f (norm (push a z))) = norm (push c z) := by
  refine h.ext ((norm.comp (push f)).comp (norm.comp (push a))) (norm.comp (push c)) ?_
  intro w hw
  simp only [LinearMap.comp_apply, push_b]
  exact norm_after (ratios_word r hw)

theorem ratios_cycle {N : ℕ} {t : Finset I} {a : I → G} {c : I → H} {f : G → H}
    (r : Ratios t a c f) {z : Chain I} (h : Over (WithLetters t) z)
    (len : Len N z) (cy : Cycle N (push a z)) : Cycle N (push c z) := by
  have hd : Over (WithLetters t) (d z) := by
    refine h.bind d ?_
    intro w hw
    rw [d_b]
    exact (over_faces w).weaken (fun _ q i hi => hw i (q.1.subset hi))
  refine ⟨len_push len _, ?_⟩
  rw [← push_d, ← ratios_norm r hd, push_d, cy.2, map_zero, map_zero]

omit [Group G] in
theorem push_support [DecidableEq G] {t : Finset (List I)} {z : Chain I}
    (h : z.support ⊆ t) (a : I → G) :
    (push a z).support ⊆ t.image (List.map a) := by
  have o : Over (fun w => w ∈ t) z := fun _ e => h e
  have q : Over (fun w => w ∈ t.image (List.map a)) (push a z) :=
    o.push a (fun w hw => mem_image.mpr ⟨w, hw, rfl⟩)
  exact fun _ e => q _ e

end BeilinsonSoule.Bar
