module

public import BeilinsonSoule.CoordinateSymbols

/-!
The image of the extra face on normalized chains. No compatible
choice of lifts for all intersections at the next level is needed.
Individual lifts respecting the assigned slots suffice.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Coordinate.Symbol

open Finset Submodule

variable {ι J U V W Y T : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq J]
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup Y] [Module ℚ Y] [AddCommGroup T]

def hit (r : J → V →+ T) (s : Finset J) (v : ι → V) :=
  ∀ j ∈ s, ∃ i, r j (v i) = 0

def mixed (c : Symbol ι V Y) (r : J → V →+ T) (s : Finset J) :=
  Submodule.span ℚ (c.ev '' {v | hit r s v})

theorem boundaries (b : Symbol ι U W) (c : Symbol ι V Y)
    (p : J → U →+ U) (comm : ∀ i j x, p i (p j x) = p j (p i x))
    (proj : ∀ i x, p i (p i x) = p i x)
    (q : J → W →ₗ[ℚ] W) (act : ∀ j v, q j (b.ev v) = b.ev fun i => p j (v i))
    (r : J → V →+ T) (d : U →+ V) (D : W →ₗ[ℚ] Y)
    (face : ∀ v, D (b.ev v) = c.ev (fun i => d (v i)))
    (down : ∀ j x, p j x = 0 → r j (d x) = 0)
    (s : Finset J)
    (lift : ∀ x, ∃ y, d y = x ∧ ∀ j ∈ s, r j x = 0 → p j y = 0)
    (z : Y) :
    (∃ w, D w = z ∧ ∀ j ∈ s, q j w = 0) ↔ z ∈ c.mixed r s := by
  have eq : (b.part p s).map D = c.mixed r s := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr ?_) ?_
    · apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      change D (b.ev v) ∈ c.mixed r s
      rw [face]
      apply Submodule.subset_span
      refine ⟨fun i => d (v i),?_,rfl⟩
      intro j hj
      obtain ⟨i,hi⟩ := hv j hj
      exact ⟨i,down _ _ hi⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      choose u hu using fun i => lift (v i)
      refine Submodule.mem_map.mpr ⟨b.ev u,b.cell p ?_,?_⟩
      · intro j hj
        obtain ⟨i,hi⟩ := hv j hj
        exact ⟨i,(hu i).2 j hj hi⟩
      · rw [face]
        exact congrArg c.ev (funext fun i => (hu i).1)
  rw [← eq,Submodule.mem_map]
  exact ⟨fun ⟨w,e,h⟩ => ⟨w,(b.normalize p comm proj q act s w).mpr h,e⟩,
    fun ⟨w,h,e⟩ => ⟨w,e,(b.normalize p comm proj q act s w).mp h⟩⟩

end BeilinsonSoule.Coordinate.Symbol
