module

public import BeilinsonSoule.HankelExtension

/-!
Minimality of the canonical suffix space. A realization of dimension d
gives a finite set of row and column tests, both of length at most d-1.
This verifies the sharp-rank hypothesis of the extension test.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Hankel

open Module WordTests Unshuffle
universe u

variable {F : Type u} [Field F] {α : Type}

def tailCol (f : List α → F) (v : List α) : List α → F := fun u => f (u ++ v)

def states (f : List α → F) : Submodule F (List α → F) :=
  Submodule.span F (Set.range (tailCol f))

def vec (f : List α → F) (v : List α) : states f :=
  ⟨tailCol f v, Submodule.subset_span (Set.mem_range_self v)⟩

def advance (F : Type u) [Field F] (a : α) : End F (List α → F) :=
  LinearMap.pi fun u => LinearMap.proj (u ++ [a])

def advanceState (f : List α → F) (a : α) : End F (states f) :=
  (advance F a).restrict (by
    suffices states f ≤ (states f).comap (advance F a) from fun _ hx => this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    change advance F a (tailCol f v) ∈ states f
    have e : advance F a (tailCol f v) = tailCol f (a :: v) := by
      funext u
      change f (u ++ [a] ++ v) = _
      simp [tailCol]
    rw [e]
    exact (vec f _).property)

def emptyEval (f : List α → F) : states f →ₗ[F] F := (LinearMap.proj []).comp (states f).subtype

variable (f : List α → F)

theorem propagate (x : states f) (w u : List α) :
    (run (advanceState f) x w).val u = x.val (u ++ w) := by
  induction w generalizing u with
  | nil => simp [run]
  | cons a t ih =>
    change (run (advanceState f) x t).val (u ++ [a]) = _
    rw [ih]
    simp

theorem suffix (w : List α) : run (advanceState f) (vec f []) w = vec f w := by
  apply Subtype.ext
  funext u
  rw [propagate]
  simp [vec, tailCol]

theorem eval (x : states f) (w : List α) : emptyEval f (run (advanceState f) x w) = x.val w := by
  exact propagate f x w []

theorem realizes [FiniteDimensional F (states f)] : Realizes f (finrank F (states f)) := by
  refine ⟨states f, inferInstance, inferInstance, inferInstance, le_rfl, advanceState f, vec f [],
    emptyEval f, fun w => ?_⟩
  rw [eval]
  simp [vec, tailCol]

theorem bounded (h : FiniteWord f) : FiniteDimensional F (states f) := by
  obtain ⟨V,add,m,fd,D,x,l,p⟩ := h
  let L : V →ₗ[F] (List α → F) := LinearMap.pi fun w => l.comp (mat D w)
  have inc : states f ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    refine ⟨run D x w,?_⟩
    funext u
    change l (mat D u (run D x w)) = f (u ++ w)
    rw [p, runApp, matRun]
  exact Submodule.finiteDimensional_of_le inc

variable [FiniteDimensional F (states f)] {r d : ℕ}

theorem seen (e : finrank F (states f) = d+1) :
    Function.Injective (observe (fun w => (LinearMap.proj w).comp (states f).subtype) d) := by
  intro x y he
  have z : ∀ t : List α, t.length < finrank F (states f) →
      emptyEval f (run (advanceState f) (x-y) t) = 0 := by
    intro t ht
    have ep : x.val t = y.val t := congrFun he ⟨t,by omega⟩
    rw [eval]
    exact sub_eq_zero.mpr ep
  apply Subtype.ext
  funext u
  have a := cutoff _ _ _ z u
  rw [eval] at a
  exact sub_eq_zero.mp a

theorem sharp (e : finrank F (states f) = d+1) (h : Fits f d r) : d+1 ≤ r := by
  obtain ⟨V,add,m,fd,l,row,col,t⟩ := h
  let L : states f →ₗ[F] (Short α d → F) :=
    observe (fun w => (LinearMap.proj w).comp (states f).subtype) d
  let S := LinearMap.range (observe row d)
  let A := S.comap L
  have gen : space (advanceState f) (vec f []) (finrank F (states f)) ≤ A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change L (run (advanceState f) (vec f []) w) ∈ S
    rw [suffix]
    refine ⟨col w,?_⟩
    funext u
    exact t _ _ u.property (by omega)
  have every (x : states f) : x ∈ A := by
    suffices states f ≤ A.map (states f).subtype by
      obtain ⟨v,hv,he⟩ := this x.property
      exact (show v = x from Subtype.ext he) ▸ hv
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact ⟨_,gen (spans (advanceState f) (vec f []) w),by rw [suffix]; rfl⟩
  let v : states f →ₗ[F] S := L.codRestrict S every
  have inj : Function.Injective v := fun _ _ h' =>
    seen f e (congrArg Subtype.val h')
  rw [← e]
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans
    ((observe row d).finrank_range_le.trans l)

theorem minimal (e : finrank F (states f) = d+1) (h : Realizes f r) : d+1 ≤ r :=
  sharp f e (h.fits _)

theorem finite_test [CharZero F] (e : finrank F (states f) = d+1)
    {R : ℕ} (le : d ≤ R) :
    (∃ h, Extension f (R+1) h) ↔ ∃ g, Sample f (R+1) g := by
  have H := realizes f
  rw [e] at H
  exact criterion le H (fun _ => sharp f e)

end BeilinsonSoule.Hankel
