module

public import BeilinsonSoule.HankelBasis

/-!
Verification of all words from the finite sample. To check cancellation
we first vary the suffix, then the prefix. For signed rotation and for a
face comparison we use a direct sum of two machines.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Hankel

open Module WordTests Unshuffle
universe u

variable {F : Type u} [Field F] {α β : Type}
    {V : Type u} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {f g : List α → F} {s r n : ℕ}

omit [FiniteDimensional F V] in
theorem runApp (D : α → End F V) (x : V) (u v : List α) :
    run D x (u ++ v) = run D (run D x v) u := by
  induction u <;> simp [run, *]

theorem Realizes.mono (h : Realizes f s) (le : s ≤ r) : Realizes f r := by
  obtain ⟨V,a,m,b,e,D,x,l,wit⟩ := h
  exact ⟨V,a,m,b,e.trans le,D,x,l,wit⟩

theorem Realizes.pull (h : Realizes f r) (z : β → α) :
    Realizes (fun t => f (t.map z)) r := by
  obtain ⟨V,a,m,b,e,D,x,l,wit⟩ := h
  have E (w : List β) : run D x (w.map z) = run (D ∘ z) x w := by
    induction w <;> simp [run, *]
  exact ⟨V,a,m,b,e,D ∘ z,x,l,fun t => by simpa only [E] using wit (t.map z)⟩

theorem Realizes.neg (h : Realizes f r) : Realizes (fun t => -f t) r := by
  obtain ⟨V,a,m,b,e,D,x,l,wit⟩ := h
  exact ⟨V,a,m,b,e,D,x,-l,fun t => congrArg Neg.neg (wit t)⟩

theorem Realizes.sub (h : Realizes f r) (k : Realizes g s) :
    Realizes (fun t => f t - g t) (r+s) := by
  obtain ⟨V,a,m,b,e,D,x,l,wit⟩ := h
  obtain ⟨W,a',m',b',e',D',x',l',wit'⟩ := k
  let T := fun i => (D i).prodMap (D' i)
  have E (w : List α) : run T (x,x') w = (run D x w,run D' x' w) := by
    induction w with
    | nil => rfl
    | cons i t ih => rw [run, ih]; rfl
  refine ⟨V × W, inferInstance, inferInstance, inferInstance, ?_, T, (x,x'),
    l.comp (LinearMap.fst F V W) - l'.comp (LinearMap.snd F V W), ?_⟩
  · rw [Module.finrank_prod]
    exact Nat.add_le_add e e'
  · intro w
    rw [E]
    exact congrArg₂ (· - ·) (wit w) (wit' w)

theorem Realizes.zero (h : Realizes f r) (test : ∀ w : List α, w.length < r → f w = 0)
    (w : List α) : f w = 0 := by
  obtain ⟨V,a,m,b,e,D,x,l,wit⟩ := h
  rw [wit]
  exact cutoff D x l (fun t ht => (wit t).symm.trans (test t (ht.trans_le e))) w

theorem Realizes.eq (h : Realizes f r) (k : Realizes g s)
    (test : ∀ w : List α, w.length < r+s → f w = g w) (w : List α) : f w = g w :=
  sub_eq_zero.mp ((h.sub k).zero (fun t ht => sub_eq_zero.mpr (test t ht)) w)

theorem Realizes.turn (h : Realizes f r) (a : α)
    (test : ∀ w : List α, w.length < 2*r → f (a :: w) = -f (w ++ [a])) (w : List α) :
    f (a :: w) = -f (w ++ [a]) := by
  obtain ⟨V,add,m,b,e,D,x,l,wit⟩ := h
  have h₁ : Realizes (fun t => f (a :: t)) r :=
    ⟨V,add,m,b,e,D,x,l.comp (D a),fun t => wit (a :: t)⟩
  have h₂ : Realizes (fun t => f (t ++ [a])) r :=
    ⟨V,add,m,b,e,D,D a x,l,fun t => (wit (t ++ [a])).trans (congrArg l (runApp D x t [a]))⟩
  exact h₁.eq h₂.neg (fun t ht => test t (by omega)) w

theorem Realizes.drop (h : Realizes f r)
    (test : ∀ (u : List α) (a : α) (t : List α), u.length + t.length + 2 ≤ 2*r →
      f (u ++ [a,a] ++ t) = f (u ++ t))
    (u : List α) (a : α) (v : List α) : f (u ++ [a,a] ++ v) = f (u ++ v) := by
  obtain ⟨V,add,m,b,e,D,x,l,wit⟩ := h
  let A : End F V := D a * D a - 1
  have E (y z : List α) :
      f (y ++ [a,a] ++ z) = f (y ++ z) ↔
      l (run D (A (run D x z)) y) = 0 := by
    rw [wit, wit, List.append_assoc, runApp, runApp _ _ [a,a], runApp _ _ y z]
    simp only [A, LinearMap.sub_apply, End.mul_apply, End.one_apply, run, ← matRun,
      map_sub, sub_eq_zero]
  let p := A (run D x v)
  apply (E u v).mpr
  change l (run D p u) = _
  apply cutoff D p l _ u
  intro t ht
  rw [← matRun]
  change (l.comp (mat D t)).comp A (run D x v) = 0
  apply cutoff D x _ _ v
  intro z hz
  simp only [LinearMap.comp_apply, matRun]
  exact (E t z).mp (test t a z (by omega))

theorem all_laws [CharZero F] (h : Realizes f r)
    (rot : ∀ (a : α) (t : List α), t.length < 2*r → f (a :: t) = -f (t ++ [a]))
    (red : ∀ (u : List α) (a : α) (t : List α), u.length + t.length + 2 ≤ 2*r →
      f (u ++ [a,a] ++ t) = f (u ++ t)) :
    Law f :=
  ⟨fun a => h.turn a (rot a), h.drop red, parity fun a => h.turn a (rot a)⟩

end BeilinsonSoule.Hankel
