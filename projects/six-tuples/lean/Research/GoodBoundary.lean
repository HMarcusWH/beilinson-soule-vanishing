module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Tactic.Abel

/-!
Two uses of exactness in the generation theorem. The first is relative
to the subcomplex with distinct residual cross ratios. The second uses
the ordinary wedge only on the anti-invariant summand.
-/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.GoodBoundary

variable {C₃ C₄ C₅ R₃ R₄ R₅ G₃ G₄ : Type}
    [AddCommGroup C₃] [AddCommGroup C₄] [AddCommGroup C₅]
    [AddCommGroup R₃] [AddCommGroup R₄] [AddCommGroup R₅]
    [AddCommGroup G₃] [AddCommGroup G₄]

theorem remove_bad (d : C₄ →+ C₃) (e : C₅ →+ C₄)
    (r : R₄ →+ R₃) (s : R₅ →+ R₄)
    (p : C₃ →+ R₃) (q : C₄ →+ R₄) (t : C₅ →+ R₅)
    (i : G₃ →+ C₃) (j : G₄ →+ C₄) (g : G₄ →+ G₃)
    (hd : ∀ a, d (e a) = 0)
    (hq : ∀ a, r (q a) = p (d a))
    (ht : ∀ a, s (t a) = q (e a))
    (hp : ∀ a, p (i a) = 0) (hg : ∀ a, i (g a) = d (j a))
    (hin : Function.Injective i) (hsur : Function.Surjective t)
    (exactC : ∀ a, q a = 0 → ∃ b, j b = a)
    (exactR : ∀ a, r a = 0 → ∃ b, s b = a)
    (x : G₃) (w : C₄) (h : d w = i x) : ∃ y, g y = x := by
  obtain ⟨z,hz⟩ := exactR (q w) (by rw [hq,h,hp])
  obtain ⟨u,rfl⟩ := hsur z
  rw [ht] at hz
  obtain ⟨y,hy⟩ := exactC (w-e u) (by rw [map_sub,hz,sub_self])
  exact ⟨y,hin (by rw [hg,hy,map_sub,hd,sub_zero,h])⟩

theorem relative_exact (r : R₄ →+ R₃) (s : R₅ →+ R₄)
    (h : R₃ →+ R₄) (k : R₄ →+ R₅)
    (contract : ∀ x, s (k x) + h (r x) = x)
    (x : R₄) (hx : r x = 0) : ∃ z, s z = x :=
  ⟨k x, by simpa only [hx,map_zero,add_zero] using contract x⟩

variable {A M T W : Type} [AddCommGroup A] [AddCommGroup M]
    [AddCommGroup T] [AddCommGroup W]

structure Input (G₃ G₄ C₃ C₄ A M T W : Type)
    [AddCommGroup G₃] [AddCommGroup G₄] [AddCommGroup C₃] [AddCommGroup C₄]
    [AddCommGroup A] [AddCommGroup M] [AddCommGroup T] [AddCommGroup W] where
  good : G₄ →+ G₃
  allFaces : C₄ →+ C₃
  incl : G₃ →+ C₃
  tri : G₃ →+ A
  proj : G₃ →+ G₃
  log : A →+ T
  delta : A →+ M
  wedge : C₃ →+ W
  mixed : W →+ M
  tri_cover : ∀ a, log a = 0 → ∃ b, tri b = a
  anti_tri : ∀ u, tri (proj u) = tri u
  comparison : ∀ u, mixed (wedge (incl u)) = delta (tri u)
  faithful : ∀ u, mixed (wedge (incl (proj u))) = 0 → wedge (incl (proj u)) = 0
  ordinary : ∀ u, wedge (incl (proj u)) = 0 → ∃ z, allFaces z = incl (proj u)
  good_only : ∀ u z, allFaces z = incl u → ∃ b, good b = u
  tri_log : ∀ u, log (tri u) = 0
  five_wedge : ∀ b, wedge (incl (good b)) = 0

variable (R : Input G₃ G₄ C₃ C₄ A M T W)

theorem projection (u : G₃) (h : R.delta (R.tri u) = 0) :
    R.wedge (R.incl (R.proj u)) = 0 :=
  R.faithful u (by rw [R.comparison,R.anti_tri,h])

theorem generate (x : A) (hx : R.log x = 0) (hd : R.delta x = 0) :
    ∃ b, R.tri (R.good b) = x := by
  obtain ⟨u,rfl⟩ := R.tri_cover _ hx
  obtain ⟨z,hz⟩ := R.ordinary u (projection R u hd)
  obtain ⟨b,hb⟩ := R.good_only _ z hz
  exact ⟨b,by rw [hb,R.anti_tri]⟩

theorem cycle (b : G₄) :
    R.log (R.tri (R.good b)) = 0 ∧ R.delta (R.tri (R.good b)) = 0 := by
  exact ⟨R.tri_log _,by rw [← R.comparison,R.five_wedge,map_zero]⟩

theorem exact_presentation (x : A) :
    (R.log x = 0 ∧ R.delta x = 0) ↔ ∃ b, R.tri (R.good b) = x := by
  constructor
  · exact fun h => generate R _ h.1 h.2
  · rintro ⟨b,rfl⟩
    exact cycle R b

end BeilinsonSoule.GoodBoundary
