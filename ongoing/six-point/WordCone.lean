import WordFaces

/-!
Cone a normalized finite-dimensional matrix coefficient on loops.
There is one extra invertible arrow. The statement covers arbitrarily long
words simultaneously, with no restriction on the characteristic.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I J V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def rename (r : I → J) (w : Path I) : Path J :=
  w.map fun x => (r x.1,r x.2)

theorem travel_rename (A : J → V ≃ₗ[k] V) (r : I → J) (w : Path I) :
    travel A (rename r w) = travel (A ∘ r) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change (travel A (rename r w)).trans _ = (travel (A ∘ r) w).trans _
    rw [ih]
    rfl

theorem travel_intertwine {A : I → V ≃ₗ[k] V} {B : I → W ≃ₗ[k] W}
    {f : V →ₗ[k] W} {w : Path I}
    (h : ∀ a ∈ w, ∀ x, step B a (f x) = f (step A a x)) (x : V) :
    travel B w (f x) = f (travel A w x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change step B a (travel B w (f x)) = f (step A a (travel A w x))
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), h a (List.mem_cons_self ..)]

variable (A : I → V ≃ₗ[k] V) (v : V) (l : V →ₗ[k] k)

theorem step_embed (b : Letter I) (x : V) :
    step (frame A v) b (embed A v x) = embed A v (step A b x) := by
  apply (frame A v b.2).injective
  change frame A v b.2 ((frame A v b.2).symm (frame A v b.1 (embed A v x))) = _
  rw [LinearEquiv.apply_symm_apply, frame_apply, frame_apply]
  simp [step]

theorem cone_limits (i : I) (b : Letter (Option I))
    (h : b.1 ≠ some i ∧ b.2 ≠ some i) {w : Cube I V} (hw : w ∈ limits k i V) :
    step (cone A v) b w ∈ limits k i V := by
  have hh : cone A v b.1 w ∈ limits k i V := by
    cases e : b.1 with
    | none => exact hw
    | some j =>
      have hj : j ≠ i := fun t => h.1 (by rw [e,t])
      exact shift_limits (p := fromBase A v) (q := fromOther A v) (a := A j) hj hw
  change (cone A v b.2).symm _ ∈ _
  cases e : b.2 with
  | none => exact hh
  | some j =>
    have hj : j ≠ i := fun t => h.2 (by rw [e,t])
    exact shift_limits (p := fromOther A v) (q := fromBase A v) (a := (A j).symm) hj hh

theorem cone_side (i : I) {w : Path (Option I)} (hw : avoid (some i) w) :
    travel (cone A v) w (embed A v v) ∈ limits k i V := by
  induction w with
  | nil => exact embed_limits A v i
  | cons b w ih =>
    obtain ⟨hb,ht⟩ := (avoid_cons ..).mp hw
    exact cone_limits A v i b hb (ih ht)

theorem cone_coefficients (h : ReadsZero A v l) :
    (∀ w : Path I, inspect I l (travel (cone A v) (rename some w) (embed A v v)) =
      l (travel A w v)) ∧
    (∀ i : I, ∀ w : Path (Option I), avoid (some i) w →
      inspect I l (travel (cone A v) w (embed A v v)) = 0) := by
  refine ⟨fun w => ?_,fun i w hw => inspect_limits l i (cone_side A v i hw)⟩
  rw [travel_rename]
  change inspect I l (travel (frame A v) w (embed A v v)) = _
  rw [travel_intertwine (A := A) (fun b _ => step_embed A v b),inspect_embed A v h]

theorem cone_size [Fintype I] [FiniteDimensional k V] :
    finrank k (Cube I V) = 2 ^ Fintype.card I * finrank k V := by
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_set]

#print axioms travel_rename
#print axioms travel_intertwine
#print axioms step_embed
#print axioms cone_limits
#print axioms cone_side
#print axioms cone_coefficients
#print axioms cone_size

end WeightProof.Recognizable
