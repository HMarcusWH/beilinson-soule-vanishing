module

public import BeilinsonSoule.HankelBasis

/-!
The extension across a flat pair of consecutive word matrices. Split the
map from formal sums of short suffixes to the column space. The shift of
the prefix tests proves that the new operators act on every short column,
independently of the splitting.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Hankel

open Module WordTests
universe u

variable {F : Type u} [Field F] {α : Type}
    {V : Type u} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {f : List α → F} {k d R : ℕ} {row : List α → V →ₗ[F] F} {col : List α → V}

theorem shift (h : Entries f (k+1) row col) (lo : ∀ r, Fits f k r → finrank F V ≤ r)
    (a : α) : ∃ T : End F V,
      (∀ u, u.length ≤ k → (row u).comp T = row (u ++ [a])) ∧
      (∀ v, v.length ≤ k → T (col v) = col (a :: v)) := by
  classical
  have sm : Entries f k row col := fun x y hx hy =>
    h x y (hx.trans (Nat.le_succ _)) (hy.trans (Nat.le_succ _))
  obtain ⟨s,hs⟩ := (combine F col k).exists_rightInverse_of_surjective (reach sm lo)
  let A := combine F (fun w => col (a :: w)) k
  let T := A.comp s
  have front (u : List α) (hu : u.length ≤ k) :
      (row u).comp T = row (u ++ [a]) := by
    have e : (row u).comp A = (row (u ++ [a])).comp (combine F col k) := by
      apply Finsupp.lhom_ext
      intro i z
      simp [A, combine, h u (a :: i.val) (by omega) (by simp [i.property]),
        h (u ++ [a]) i.val (by simp [hu]) (by have := i.property; omega)]
    change (row u).comp (A.comp s) = _
    rw [← LinearMap.comp_assoc, e, LinearMap.comp_assoc, hs, LinearMap.comp_id]
  refine ⟨T,front,?_⟩
  intro v hv
  apply separate sm lo
  funext u
  change (row u.val).comp T (col v) = row u.val (col (a :: v))
  rw [front _ u.property, h _ _ (by simp [u.property]) (by omega),
    h _ _ (by have := u.property; omega) (by simp [hv])]
  simp

theorem realize (h : Entries f (k+1) row col) (lo : ∀ r, Fits f k r → finrank F V ≤ r) :
    ∃ (g : List α → F), Realizes g (finrank F V) ∧
      ∀ w : List α, w.length ≤ 2*(k+1) → g w = f w := by
  choose D r c using fun a => shift h lo a
  let g := fun w => row [] (run D (col []) w)
  have suff (v : List α) (hv : v.length ≤ k+1) :
      run D (col []) v = col v := by
    induction v with
    | nil => rfl
    | cons a t ih =>
      rw [run, ih (by simp at hv; omega), c _ t (by simpa using hv)]
  have pref (x u v : List α) (hu : x.length + u.length ≤ k+1) :
      row x (run D (col []) (u ++ v)) = row (x ++ u) (run D (col []) v) := by
    induction u generalizing x with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons] at hu
      rw [List.cons_append, run]
      change (row x).comp (D a) _ = _
      rw [r a x (by omega), ih (x ++ [a]) (by simp; omega)]
      simp
  refine ⟨g, ⟨V, inferInstance, inferInstance, inferInstance, le_rfl, D, col [], row [],
    fun _ => rfl⟩, ?_⟩
  intro w hw
  let u := w.take (k+1)
  let v := w.drop (k+1)
  have hu : u.length ≤ k+1 := by simp [u]
  have hv : v.length ≤ k+1 := by simp [v]; omega
  have e : u ++ v = w := List.take_append_drop _ _
  rw [← e]
  unfold g
  rw [pref [] u v (by simpa), List.nil_append, suff v hv, h _ _ hu hv]

theorem crossing (hd : d ≤ R) (lo : ∀ r, Fits f d r → d + 1 ≤ r)
    (fits : Fits f (R+1) (R+1)) :
    ∃ k, d ≤ k ∧ k ≤ R ∧ Fits f (k+1) (k+1) ∧ ∀ r, Fits f k r → k + 1 ≤ r := by
  induction R, hd using Nat.le_induction with
  | base => exact ⟨d, le_rfl, le_rfl, fits, lo⟩
  | succ R hd ih =>
    by_cases h : Fits f (R+1) (R+1)
    · obtain ⟨k,a,b,c,e⟩ := ih h
      exact ⟨k,a,by omega,c,e⟩
    · refine ⟨_,hd.trans (Nat.le_succ _),le_rfl,fits,?_⟩
      intro r hr
      by_contra! hr'
      exact h (hr.mono le_rfl (by omega))

theorem flat (hd : d ≤ R) (lo : ∀ r, Fits f d r → d + 1 ≤ r)
    (fits : Fits f (R+1) (R+1)) :
    ∃ k, d ≤ k ∧ k ≤ R ∧ ∃ g : List α → F,
      Realizes g (k+1) ∧ ∀ w : List α, w.length ≤ 2*(k+1) → g w = f w := by
  obtain ⟨k,dk,kr,⟨V,add,mod,fd,le,row,col,h⟩,del⟩ := crossing hd lo fits
  obtain ⟨g,⟨W,a,m,b,e,D,x,l,wit⟩,agr⟩ := realize h fun r hr => le.trans (del r hr)
  exact ⟨k,dk,kr,g,⟨W,a,m,b,e.trans le,D,x,l,wit⟩,agr⟩

end BeilinsonSoule.Hankel
