module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Abel

/-!
Top chains of a sector. The coefficient group can vary from chamber
to chamber. Every panel oriented outwards determines the coefficient
on its farther side. A strip is saturated when the far coefficient
detects the corresponding equation at infinity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.Sector

structure System where
  C : Type
  root : C
  X : C → Type
  [add : ∀ i, AddCommGroup (X i)]
  beyond : C → C → Prop
  step : ∀ i j, beyond i j → X i →+ X j
  height : C → ℕ
  gallery : ∀ j, j ≠ root → ∃ i, beyond i j ∧ height i < height j
  project : ∀ i, X root →+ X i
  id : ∀ x, project root x = x
  agree : ∀ i j h x, step i j h (project i x) = project j x
  wall : ∀ i, X i → Prop
  transport : ∀ i x, wall root x → wall i (project i x)
  direction : Bool → X root → Prop
  strip : ∀ b (S : Set C), S.Finite → ∃ i, i ∉ S ∧ ∀ x, project i x = 0 → direction b x
  box : Set C
  bounded : box.Finite
  outside : ∀ i, i ∉ box → ∃ b, ∀ x, direction b x → project i x = 0

attribute [instance] System.add

variable (s : System)

def Pass (x : s.X s.root) : Prop :=
  s.wall s.root x ∧ s.direction false x ∧ s.direction true x

def Cycle (c : ∀ i, s.X i) : Prop :=
  (∀ i j h, s.step i j h (c i) = c j) ∧ (∀ i, s.wall i (c i)) ∧
  {i | c i ≠ 0}.Finite

def extend (x : s.X s.root) (i : s.C) := s.project i x

theorem forced (c : ∀ i, s.X i)
    (hc : ∀ i j h, s.step i j h (c i) = c j) :
    extend s (c s.root) = c := by
  funext j
  induction j using (measure s.height).wf.induction with
  | h j ih =>
    by_cases hj : j = s.root
    · subst j
      exact s.id _
    obtain ⟨i,hij,hi⟩ := s.gallery j hj
    have e : s.project i (c s.root) = c i := ih i hi
    exact (s.agree i j hij _).symm.trans ((congrArg (s.step i j hij) e).trans (hc i j hij))

theorem support (x : s.X s.root)
    (h : ∀ b, s.direction b x) : {i | extend s x i ≠ 0} ⊆ s.box := by
  intro i hi
  by_contra hb
  obtain ⟨b,hb⟩ := s.outside i hb
  exact hi (hb x (h b))

theorem needed (c : ∀ i, s.X i) (h : Cycle s c) : Pass s (c s.root) := by
  have far (b : Bool) : s.direction b (c s.root) := by
    obtain ⟨i,hi,e⟩ := s.strip b _ h.2.2
    have h0 : c i = 0 := by
      by_contra h'
      exact hi h'
    apply e
    change extend s (c s.root) i = 0
    exact (congrFun (forced s c h.1) i).trans h0
  exact ⟨h.2.1 s.root, far false, far true⟩

theorem sufficient (x : s.X s.root) (h : Pass s x) : Cycle s (extend s x) := by
  have far : ∀ b, s.direction b x := by
    intro b
    cases b
    · exact h.2.1
    · exact h.2.2
  exact ⟨fun i j e => s.agree i j e x,fun i => s.transport i x h.1,
    s.bounded.subset (support s x far)⟩

def firstChamber : {c // Cycle s c} ≃ {x // Pass s x} where
  toFun c := ⟨c.1 s.root,needed s c.1 c.2⟩
  invFun x := ⟨extend s x.1,sufficient s x.1 x.2⟩
  left_inv c := Subtype.ext (forced s c.1 c.2.1)
  right_inv x := Subtype.ext (s.id x.1)

theorem iff_cycle (c : ∀ i, s.X i) :
    Cycle s c ↔ ∃ x, Pass s x ∧ extend s x = c := by
  constructor
  · intro h
    exact ⟨_,needed s c h,forced s c h.1⟩
  · rintro ⟨x,h,rfl⟩
    exact sufficient s x h

theorem no_cycle (h : ∀ x, Pass s x → x = 0) (c : ∀ i, s.X i)
    (hc : Cycle s c) : ∀ i, c i = 0 := by
  obtain ⟨x, hx, rfl⟩ := (iff_cycle s c).mp hc
  intro i
  rw [h x hx]
  exact map_zero (s.project i)

end BeilinsonSoule.Sector
