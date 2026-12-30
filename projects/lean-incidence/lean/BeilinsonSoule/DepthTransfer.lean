module

public import BeilinsonSoule.DepthOrders
public import BeilinsonSoule.CoverComparison

/-!
A single fixed finite list of two-chain coefficients suffices at all
orders. Replacing each simple term requires only four deep terms.
Only the sum over a coefficient, rather than each simple wedge in
the resulting boundary, is required to lie in the relation space.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Depth

open Finset

variable {F V W Y : Type*} [Field F] [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup Y]

namespace Pairing

theorem pack (B : Pairing F W) (D : Group F) (z : W) (h : B.Four D z) :
    ∃ a b : Fin 4 → F, (∀ i, D.ok (a i) ∧ D.ok (b i)) ∧
      ∑ i, B.ev (a i) (b i) = z := by
  obtain ⟨_,_,⟨a,b,c,d,ha,hb,hc,hd,rfl⟩,⟨e,f,g,h,he,hf,hg,hh,rfl⟩,rfl⟩ := h
  refine ⟨![a,d,f,g],![b,c,e,h],?_,?_⟩
  · intro i
    fin_cases i <;> simp [ha,hb,hc,hd,he,hf,hg,hh]
  · simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change B.ev a b + (B.ev d c + (B.ev f e + B.ev g h)) = _
    rw [B.skew d c (D.nz _ hd) (D.nz _ hc),B.skew f e (D.nz _ hf) (D.nz _ he)]
    abel

end Pairing

variable {J : Type*} [Fintype J]

/-- The subgroups X and Z contain the Steinberg coefficients before
and after the boundary. The coordinates J and the source wedges are
fixed before a depth is specified. -/
theorem move (X : AddSubgroup V) (Z : AddSubgroup Y)
    (boundary : V →+ Y) (chain : ∀ v ∈ X, boundary v ∈ Z)
    (cell : J → F → F → V) (a b : J → F)
    (cycle : boundary (∑ j, cell j (a j) (b j)) ∈ Z)
    (D : J → Group F)
    (replace : ∀ j, ∃ u v : Fin 4 → F,
       (∀ i, (D j).ok (u i) ∧ (D j).ok (v i)) ∧
       cell j (a j) (b j) - ∑ i, cell j (u i) (v i) ∈ X) :
    ∃ u v : J → Fin 4 → F, (∀ j i, (D j).ok (u j i) ∧ (D j).ok (v j i)) ∧
      boundary (∑ j, ∑ i, cell j (u j i) (v j i)) ∈ Z ∧
      ∃ w ∈ X, boundary w = boundary (∑ j, cell j (a j) (b j)) -
        boundary (∑ j, ∑ i, cell j (u j i) (v j i)) := by
  choose u v e h using replace
  have xs := X.sum_mem fun j (_ : j ∈ univ) => h j
  rw [sum_sub_distrib] at xs
  have t := chain _ xs
  rw [map_sub] at t
  exact ⟨u,v,e,by simpa only [sub_sub_cancel] using Z.sub_mem cycle t,
    _,xs,map_sub _ _ _⟩

theorem transfer (X : AddSubgroup V) (Z : AddSubgroup Y)
    (boundary : V →+ Y) (chain : ∀ v ∈ X, boundary v ∈ Z)
    (cell : J → F → F → V) (a b : J → F)
    (cycle : boundary (∑ j, cell j (a j) (b j)) ∈ Z)
    (D : J → Group F) (B : J → Pairing F W)
    (lift : ∀ j, ∃ f : V →+ W, (∀ x y, f (cell j x y) = (B j).ev x y) ∧
      (∀ v, v ∈ AddSubgroup.closure (Set.range fun p : F × F => cell j p.1 p.2) →
        f v = 0 → v ∈ X))
    (deep : ∀ j, (B j).Four (D j) ((B j).ev (a j) (b j))) :
    ∃ u v : J → Fin 4 → F, (∀ j i, (D j).ok (u j i) ∧ (D j).ok (v j i)) ∧
      boundary (∑ j, ∑ i, cell j (u j i) (v j i)) ∈ Z ∧
      ∃ w ∈ X, boundary w = boundary (∑ j, cell j (a j) (b j)) -
        boundary (∑ j, ∑ i, cell j (u j i) (v j i)) := by
  apply move X Z boundary chain cell a b cycle D
  intro j
  obtain ⟨u,v,h,e⟩ := (B j).pack _ _ (deep j)
  obtain ⟨f,ef,k⟩ := lift j
  refine ⟨u,v,h,k _ ?_ ?_⟩
  · exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨(a j,b j),rfl⟩)
      (AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.subset_closure ⟨(u i,v i),rfl⟩))
  · simp only [map_sub,map_sum,ef,e,sub_self]

end BeilinsonSoule.Depth
