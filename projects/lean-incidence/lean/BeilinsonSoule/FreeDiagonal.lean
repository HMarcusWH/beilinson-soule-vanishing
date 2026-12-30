module

public import Mathlib.CategoryTheory.Functor.Basic

/-!
The diagonal calculation for free actions on isomorphism strings.

For fixed objects, a simplex of the nerve is represented by its transitions
between arbitrary vertices. The reverse transition is automatically inverse.
On the diagonal, the transitions for the free action at every vertex are
intertwined by the arrows of the underlying string. The diagonal is
naturally two strings with the same objects, in any category.
-/

@[expose] public section

namespace BeilinsonSoule.FreeDiagonal
open CategoryTheory

variable {C D I J : Type*} [Category C] [Category D] {T : I → C}

structure StringOf (T : I → C) where
  arrow : ∀ i j, T i ⟶ T j
  unit : ∀ i, arrow i i = 𝟙 _
  trans : ∀ i j k, arrow i j ≫ arrow j k = arrow i k

attribute [simp] StringOf.unit StringOf.trans

structure Action (T : I → C) where
  base : StringOf T
  x : ∀ v : I, I → I → (T v ⟶ T v)
  unit : ∀ v i, x v i i = 𝟙 _
  trans : ∀ v i j k, x v i j ≫ x v j k = x v i k
  inter : ∀ v w i j, base.arrow v w ≫ x w i j = x v i j ≫ base.arrow v w

attribute [simp] Action.unit Action.trans

theorem string_ext {a b : StringOf T} (h : ∀ i j, a.arrow i j = b.arrow i j) :
    a = b := by
  cases a
  cases b
  simp only [StringOf.mk.injEq]
  exact funext fun i => funext (h i)

theorem action_ext {a b : Action T} (h : a.base = b.base)
    (e : ∀ v i j, a.x v i j = b.x v i j) : a = b := by
  cases a
  cases b
  simp only [Action.mk.injEq]
  exact ⟨h,funext fun v => funext fun i => funext (e v i)⟩

theorem StringOf.compose (a : StringOf T) (i j k : I) {U : C} (f : T k ⟶ U) :
    a.arrow i j ≫ a.arrow j k ≫ f = a.arrow i k ≫ f := by
  rw [← Category.assoc, a.trans]

def second (p : Action T) : StringOf T where
  arrow i j := p.x i i j ≫ p.base.arrow i j
  unit i := by simp
  trans i j k := by
    rw [Category.assoc, ← Category.assoc (p.base.arrow i j), p.inter,
        Category.assoc, p.base.trans, ← Category.assoc, p.trans]

def pair (p : Action T) := (p.base, second p)

def recover (q : StringOf T × StringOf T) : Action T where
  base := q.1
  x v i j := q.1.arrow v i ≫ q.2.arrow i j ≫ q.1.arrow j v
  unit v i := by simp
  trans v i j k := by
    simp [Category.assoc, StringOf.compose]
  inter v w i j := by
    simp [Category.assoc, StringOf.compose]

theorem pair_recover (q : StringOf T × StringOf T) : pair (recover q) = q := by
  apply Prod.ext
  · rfl
  apply string_ext
  intro i j
  simp [pair, second, recover]

theorem recover_pair (p : Action T) : recover (pair p) = p := by
  apply action_ext
  · rfl
  intro v i j
  change p.base.arrow v i ≫ (p.x i i j ≫ p.base.arrow i j) ≫ p.base.arrow j v = _
  rw [Category.assoc, p.base.trans, ← Category.assoc, p.inter]
  simp [Category.assoc]

def equivalence (T : I → C) : Action T ≃ (StringOf T × StringOf T) where
  toFun := pair
  invFun := recover
  left_inv := recover_pair
  right_inv := pair_recover

def pull (f : J → I) (a : StringOf T) : StringOf (T ∘ f) where
  arrow i j := a.arrow (f i) (f j)
  unit i := a.unit (f i)
  trans i j k := a.trans (f i) (f j) (f k)

def restrict (f : J → I) (p : Action T) : Action (T ∘ f) where
  base := pull f p.base
  x v i j := p.x (f v) (f i) (f j)
  unit v i := p.unit (f v) (f i)
  trans v i j k := p.trans (f v) (f i) (f j) (f k)
  inter v w i j := p.inter (f v) (f w) (f i) (f j)

/-- All faces, degeneracies and permutations at once. -/
theorem natural (f : J → I) (p : Action T) :
    pair (restrict f p) = Prod.map (pull f) (pull f) (pair p) := rfl

def push (F : C ⥤ D) (a : StringOf T) : StringOf (F.obj ∘ T) where
  arrow i j := F.map (a.arrow i j)
  unit i := by rw [a.unit, F.map_id]; rfl
  trans i j k := by rw [← F.map_comp, a.trans]

def applyFunctor (F : C ⥤ D) (p : Action T) : Action (F.obj ∘ T) where
  base := push F p.base
  x v i j := F.map (p.x v i j)
  unit v i := by rw [p.unit, F.map_id]; rfl
  trans v i j k := by rw [← F.map_comp, p.trans]
  inter v w i j := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, p.inter]

theorem functorial (F : C ⥤ D) (p : Action T) :
    pair (applyFunctor F p) = Prod.map (push F) (push F) (pair p) := by
  apply Prod.ext
  · rfl
  apply string_ext
  intro i j
  exact (F.map_comp _ _).symm

def constant (a : StringOf T) : Action T where
  base := a
  x v _ _ := 𝟙 (T v)
  unit _ _ := rfl
  trans _ _ _ _ := by simp
  inter _ _ _ _ := by simp

theorem on_constant (a : StringOf T) : pair (constant a) = (a,a) := by
  apply Prod.ext
  · rfl
  apply string_ext
  intro i j
  exact Category.id_comp _

/-- The horizontal string lies over identity transitions and becomes the
second factor in the diagonal description. -/
def horizontal (X : C) (a : StringOf (fun _ : I => X)) :
    Action (fun _ : I => X) where
  base := {
    arrow := fun _ _ => 𝟙 X
    unit := fun _ => rfl
    trans := fun _ _ _ => Category.id_comp _ }
  x _ := a.arrow
  unit _ := a.unit
  trans _ := a.trans
  inter _ _ _ _ := by simp

theorem on_horizontal (X : C) (a : StringOf (fun _ : I => X)) :
    (pair (horizontal X a)).2 = a := by
  apply string_ext
  intro i j
  exact Category.comp_id _

end BeilinsonSoule.FreeDiagonal
