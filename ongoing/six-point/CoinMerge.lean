import CoinFractions

/-!
Internal merges in a monoid bar, including deletion of the last entry.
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


variable {U V : Type} [AddCommGroup U] [AddCommGroup V]

def rest (f : List M → V) (x : M) : List M → V
  | [] => f []
  | y::L => f ((x*y)::L) - rest (fun K => f (x::K)) y L

theorem rest_sub (f g : List M → V) (x : M) (L : List M) :
    rest (fun K => f K - g K) x L = rest f x L - rest g x L := by
  induction L generalizing f g x with
  | nil => rfl
  | cons y L ih =>
    rw [rest,rest,rest,ih]
    abel

theorem rest_map (φ : U →+ V) (f : List M → U) (x : M) (L : List M) :
    φ (rest f x L) = rest (fun K => φ (f K)) x L := by
  induction L generalizing x f with
  | nil => rfl
  | cons y L ih => rw [rest,map_sub,rest,ih]

theorem rest_list (φ : M →* N) (f : List N → V) (x : M) (L : List M) :
    rest f (φ x) (L.map φ) = rest (fun K => f (K.map φ)) x L := by
  induction L generalizing x f with
  | nil => rfl
  | cons y L ih =>
    rw [List.map_cons,rest,rest,ih,List.map_cons,map_mul]
    rfl

theorem rest_congr {f g : List M → V} (x : M) (L : List M)
    (h : ∀ K : List M, K.length = L.length → f K = g K) :
    rest f x L = rest g x L := by
  induction L generalizing f g x with
  | nil => exact h [] rfl
  | cons y L ih =>
    rw [rest,rest,h (x*y::L) rfl,ih (f := fun K => f (x::K)) (g := fun K => g (x::K))]
    exact fun K hk => h _ (by simp [hk])

theorem rest_null (x : M) (L : List M) :
    rest (fun _ => (0 : V)) x L = 0 := by
  induction L generalizing x with
  | nil => rfl
  | cons y L ih => rw [rest,ih,sub_zero]

theorem rest_mul (f : List M → V) (x y : M) (L : List M) :
    rest (rest f x) y L = rest f (x*y) L := by
  induction L generalizing f x y with
  | nil => rfl
  | cons z L ih =>
    rw [rest,rest,rest]
    change f (x*(y*z)::L) - rest (fun K => f (x::K)) (y*z) L -
        rest (fun S => f (x*y::S) - rest (fun K => f (x::K)) y S) z L = _
    rw [rest_sub,ih,mul_assoc]
    abel

def Clean (f : List M → V) := ∀ L, 1 ∈ L → f L = 0

def Strict (f : List M → V) (p : ℕ) := ∀ L : List M, L.length ≠ p → f L = 0

theorem rest_clean {f : List M → V} (h : Clean f) (x : M) {L : List M} (hl : 1 ∈ L) :
    rest f x L = 0 := by
  induction L generalizing x f with
  | nil => simp at hl
  | cons y L ih =>
    rw [rest]
    rcases List.mem_cons.mp hl with rfl|hs
    · have he (K : List M) : f (x::1::K) = 0 := h _ (by simp)
      cases L with
      | nil => simp [rest]
      | cons z L =>
        rw [rest,show (fun K => f (x::1::K)) = fun _ => 0 from funext he,rest_null]
        simp
    rw [h _ (List.mem_cons_of_mem _ hs),ih (fun K hk => h _ (List.mem_cons_of_mem x hk)) y hs,
      sub_zero]

#print axioms rest_sub
#print axioms rest_map
#print axioms rest_list
#print axioms rest_congr
#print axioms rest_null
#print axioms rest_mul
#print axioms rest_clean

end WeightProof.LinearBar
