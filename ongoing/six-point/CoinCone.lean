import CoinMarks
import CoinMean

/-!
Averaged insertion of a monoid element before the first edge.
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

def lead (K : List G) := K.headD 1

def behind (ι : M →* G) (a : G → M) (K : List G) : List G :=
  K.map fun t => t / ι (a (lead K))

def insertHead (ι : M →* G) (a : G → M) (f : RowForm G M) (K : List G) (L : List M) :=
  f (behind ι a K) (a (lead K)::L)

def front (ι : M →* G) (μ : ((G → M) → ℚ) →ₗ[ℚ] ℚ)
    (f : RowForm G M) (K : List G) (L : List M) :=
  μ (fun a => insertHead ι a f K L)

theorem behind_turn (ι : M →* G) (a : G → M) (K : List G) :
    turn ι (a (lead K)) (behind ι a K) = K := by
  simp [behind,turn,List.map_map,Function.comp_def]

theorem fit_insert {a : G → M} {x : M} (h : Fits ι {(lead K,x)} a) (hk : K ≠ []) (f : RowForm G M) :
    insertHead ι a f (turn ι x K) L =
    f (behind ι a K) (a (lead K)*x::L) := by
  have he : a (lead (turn ι x K)) = x * a (lead K) := by
    have hu := h (lead K,x) (Finset.mem_singleton_self _)
    cases K with
    | nil => exact (hk rfl).elim
    | cons t K => exact hu
  have hv : behind ι a (turn ι x K) = behind ι a K := by
    rw [behind,he,behind]
    simp [turn,List.map_map,Function.comp_def]
  rw [insertHead,hv,he,mul_comm x]

theorem front_rest (ι : M →* G) (μ : ((G → M) → ℚ) →ₗ[ℚ] ℚ)
    (f : RowForm G M) (K : List G) (x : M) (L : List M) :
    rest (front ι μ f K) x L = μ (fun a => rest (insertHead ι a f K) x L) := by
  let h (J : List M) (a : G → M) := insertHead ι a f K J
  have h1 := rest_map μ.toAddMonoidHom h x L
  have h2 : (fun a => rest (insertHead ι a f K) x L) = rest h x L := by
    ext a
    exact (rest_map (Pi.evalAddMonoidHom _ a) h x L).symm
  rw [h2]
  exact h1.symm

theorem inserted_shape (ι : M →* G) (μ : ((G → M) → ℚ) →ₗ[ℚ] ℚ)
    (hs : Shape f j (p+1)) : Shape (front ι μ f) j p := by
  constructor
  · intro K hk
    ext L
    have he (a : G → M) : insertHead ι a f K L = 0 := by
      rw [insertHead,hs.1 _ (by simpa [behind] using hk)]
      rfl
    rw [front,funext he]
    exact map_zero μ
  intro K L hl
  have he (a : G → M) : insertHead ι a f K L = 0 := hs.2 _ _ (by simpa using hl)
  rw [front,funext he]
  exact map_zero μ

theorem inserted_normal (ι : M →* G) (μ : ((G → M) → ℚ) →ₗ[ℚ] ℚ)
    (h : Normal f) : Normal (front ι μ f) := by
  intro K L hl
  have he (a : G → M) : insertHead ι a f K L = 0 :=
    h _ _ (List.mem_cons_of_mem _ hl)
  rw [front,funext he]
  exact map_zero μ

#print axioms behind_turn
#print axioms fit_insert
#print axioms front_rest
#print axioms inserted_shape
#print axioms inserted_normal

end WeightProof.LinearBar
