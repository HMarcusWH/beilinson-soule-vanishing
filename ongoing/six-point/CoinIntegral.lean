import CoinCone

/-!
Acyclicity for a nonempty list of marks and positive edge degree.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.LinearBar

variable {M N G H : Type} [CommMonoid M] [CommMonoid N] [CommGroup G] [CommGroup H]
    {p q d j : ℕ}


variable {ι : M →* G}

variable {f g : RowForm G M} {K : List G} {L : List M}

variable {μ : ((G → M) → ℚ) →ₗ[ℚ] ℚ}

theorem insert_eq (hf : step ι f = 0) {x : M}
    {a : G → M} (h : Fits ι {(lead K,x)} a) (hk : K ≠ []) (L : List M) :
    insertHead ι a f (turn ι x K) L - rest (insertHead ι a f K) x L = f K (x::L) := by
  have he := congrFun (congrFun hf (behind ι a K)) (a (lead K)::x::L)
  rw [step,behind_turn,rest] at he
  rw [fit_insert h hk]
  exact (sub_eq_zero.mp he).symm

theorem step_front (hm : Mean ι μ) (hf : step ι f = 0) (hs : Shape f (j+1) (p+1)) :
    step ι (front ι μ f) = f := by
  ext K L
  by_cases hk : K = []
  · rw [(step_shape ι (inserted_shape ι μ hs)).1 K (by simp [hk]),hs.1 K (by simp [hk])]
  cases L with
  | nil => rw [hs.2 K [] (by simp)];rfl
  | cons x L =>
    rw [step,front_rest,front,← map_sub]
    exact hm {(lead K,x)} _ _ (fun _ ha => insert_eq hf ha hk L)

theorem step_solve (h : Fraction ι) (hf : step ι f = 0)
    (hs : Shape f (j+1) (p+1)) (hn : Normal f) :
    ∃ k, step ι k = f ∧ Shape k (j+1) p ∧ Normal k := by
  obtain ⟨μ,hμ⟩ := mean_exists h
  exact ⟨_,step_front hμ hf hs,inserted_shape ι μ hs,inserted_normal ι μ hn⟩

def times (a : G) (K : List G) := K.map (a * ·)

theorem times_inv (h : Fraction ι) (hf : step ι f = 0) (a : G) (K : List G) :
    f (times a K) [] = f K [] := by
  have he (m : M) (J : List G) : f (turn ι m J) [] = f J [] := by
    have hu := congrFun (congrFun hf J) [m]
    rw [step,rest] at hu
    exact sub_eq_zero.mp hu
  obtain ⟨x,y,hxy⟩ := h.cover a
  have key : turn ι y (times a K) = turn ι x K := by
    simp [times,turn,List.map_map,Function.comp_def,← mul_assoc,mul_comm (ι y) a,hxy]
  exact (he y _).symm.trans (key ▸ he x _)

#print axioms insert_eq
#print axioms step_front
#print axioms step_solve
#print axioms times_inv

end WeightProof.LinearBar
