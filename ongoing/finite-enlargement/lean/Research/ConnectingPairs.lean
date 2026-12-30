module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace BeilinsonSoule.Enlargement

open Module LinearMap

/-! The two exact sequences on page 9, at the relevant homology groups.
The actual construction and exactness of the long exact sequences are inputs.
All hypotheses are pointwise to make the two needed lifts visible. -/

variable {A B C D E G : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup E] [AddCommGroup G]

/-- Let A,B,C,D,E,G stand for H4(points), H4(trivial), H3(augmentation),
H3(points), H3(pairs), H2(closed pairs) respectively.
Here u, v are the two connecting maps. -/
theorem connecting_surjective
    (u : B →+ C) (p : C →+ D) (q : E →+ C) (v : C →+ G)
    (exactP : ∀ x, p x = 0 → ∃ y, u y = x)
    (vq : ∀ e, v (q e) = 0)
    (ontoV : Function.Surjective v)
    (ontoPairs : Function.Surjective (fun e => p (q e))) :
    Function.Surjective (fun b => v (u b)) := by
  intro z
  obtain ⟨x, hx⟩ := ontoV z
  obtain ⟨e, he⟩ := ontoPairs (p x)
  change p (q e) = p x at he
  have h : p (x-q e) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨y, hy⟩ := exactP _ h
  refine ⟨y, ?_⟩
  change v (u y) = z
  rw [hy, map_sub, vq, sub_zero, hx]

theorem connecting_kernel
    (t : A →+ B) (u : B →+ C) (p : C →+ D) (q : E →+ C) (v : C →+ G)
    (exactU : ∀ y, u y = 0 ↔ ∃ a, t a = y)
    (pu : ∀ y, p (u y) = 0)
    (exactV : ∀ x, v x = 0 → ∃ e, q e = x)
    (injPairs : Function.Injective (fun e => p (q e))) (y : B) :
    v (u y) = 0 ↔ ∃ a, t a = y := by
  rw [← exactU]
  constructor
  · intro hy
    obtain ⟨e, he⟩ := exactV _ hy
    have h : e = 0 := by
      apply injPairs
      change p (q e) = p (q 0)
      rw [he, pu, map_zero, map_zero]
    rw [← he, h, map_zero]
  · intro hy
    rw [hy, map_zero]

theorem target_zero
    (u : B →+ C) (p : C →+ D) (q : E →+ C) (v : C →+ G)
    (exactP : ∀ x, p x = 0 → ∃ y, u y = x)
    (vq : ∀ e, v (q e) = 0)
    (ontoV : Function.Surjective v)
    (ontoPairs : Function.Surjective (fun e => p (q e)))
    (source : ∀ b : B, b = 0) (z : G) : z = 0 := by
  obtain ⟨b,hb⟩ := connecting_surjective u p q v exactP vq ontoV ontoPairs z
  change v (u b) = z at hb
  rw [← hb, source b, map_zero, map_zero]

end BeilinsonSoule.Enlargement
