module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose

/-!
Cocycles on cliques. Use the reflexive adjacency relation and extend
alternating cochains by zero on repetitions. All contractions are integral.
-/

@[expose] public section

namespace BeilinsonSoule.RulingLinks

variable {V G : Type*} [AddCommGroup G]
  {R : V → V → Prop} {S : V → Prop}

structure Five (R : V → V → Prop) (S : V → Prop) : Prop where
  point : ∃ a, S a
  meet : ∀ a b c d e, S a → S b → S c → S d → S e →
    ∃ z, S z ∧ R a z ∧ R b z ∧ R c z ∧ R d z ∧ R e z

def ClosedOne (R : V → V → Prop) (S : V → Prop) (f : V → V → G) :=
  ∀ a b c, S a → S b → S c → R a b → R a c → R b c →
    f a b + f b c = f a c

theorem exactOne (A : Five R S) (f : V → V → G) (hf : ClosedOne R S f)
    (sym : ∀ {a b}, R a b → R b a) :
    ∃ l : V → G, ∀ x y, S x → S y → R x y → f x y = l y - l x := by
  classical
  obtain ⟨o, ho⟩ := A.point
  have pick : ∀ x, ∃ t, S x → S t ∧ R o t ∧ R t x := by
    intro x
    by_cases h : S x
    · obtain ⟨t, ht, a, b, _⟩ := A.meet o x x x x ho h h h h
      exact ⟨t, fun _ => ⟨ht, a, sym b⟩⟩
    · exact ⟨o, fun hx => (h hx).elim⟩
  choose t ht using pick
  refine ⟨fun x => f o (t x) + f (t x) x, ?_⟩
  intro x y hx hy xy
  obtain ⟨ax, bx, cx⟩ := ht x hx
  obtain ⟨ay, by', cy⟩ := ht y hy
  obtain ⟨z, hz, oz, xz, yz, tx, ty⟩ := A.meet o x y (t x) (t y) ho hx hy ax ay
  have eqx : f o (t x) + f (t x) x = f o z - f x z := by
    rw [eq_sub_iff_add_eq, add_assoc, hf _ _ _ ax hx hz cx tx xz, hf _ _ _ ho ax hz bx oz tx]
  have eqy : f o (t y) + f (t y) y = f o z - f y z := by
    rw [eq_sub_iff_add_eq, add_assoc, hf _ _ _ ay hy hz cy ty yz, hf _ _ _ ho ay hz by' oz ty]
  dsimp only
  rw [eqx, eqy, ← hf x y z hx hy hz xy xz yz]
  abel

def Common (R : V → V → Prop) (o a b x : V) := R o x ∧ R a x ∧ R b x

structure Cover (R : V → V → Prop) (o : V) : Prop where
  refl : ∀ a, R a a
  sym : ∀ {a b}, R a b → R b a
  one : ∀ a, Five R (fun x => R o x ∧ R a x)
  two : ∀ a b, R a b → ∀ x y, Common R o a b x → Common R o a b y →
    ∃ z, Common R o a b z ∧ R x z ∧ R y z
  three : ∀ a b c, R a b → R a c → R b c →
    ∃ z, Common R o a b z ∧ R c z

def ClosedTwo (R : V → V → Prop) (f : V → V → V → G) :=
  ∀ a b c d, R a b → R a c → R a d → R b c → R b d → R c d →
    f b c d - f a c d + f a b d = f a b c

variable {o : V}

theorem exactTwo (C : Cover R o) (f : V → V → V → G)
    (hf : ClosedTwo R f) (sk : ∀ a b c, R a b → R a c → R b c → f b a c = -f a b c) :
    ∃ l : V → V → G, (∀ a b, R a b → l b a = -l a b) ∧
      ∀ a b c, R a b → R a c → R b c → l b c - l a c + l a b = f a b c := by
  classical
  have localEq (a : V) :
      ∃ g : V → G, ∀ x y, (R o x ∧ R a x) → (R o y ∧ R a y) → R x y →
        f a x y - f o x y = g y - g x := by
    apply exactOne (C.one a) (fun x y => f a x y - f o x y) _ C.sym
    rintro x y z ⟨ox, ax⟩ ⟨oy, ay⟩ ⟨oz, az⟩ xy xz yz
    change f a x y - f o x y + (f a y z - f o y z) = f a x z - f o x z
    rw [← hf a x y z ax ay az xy xz yz, ← hf o x y z ox oy oz xy xz yz]
    abel
  choose g hg using localEq
  let val (a b x : V) := f a b x + g b x - g a x
  have edge (a b x y : V) (ab : R a b) (hx : Common R o a b x)
      (hy : Common R o a b y) (xy : R x y) : val a b x = val a b y := by
    obtain ⟨ox, ax, bx⟩ := hx
    obtain ⟨oy, ay, by'⟩ := hy
    have ha := hg a x y ⟨ox, ax⟩ ⟨oy, ay⟩ xy
    have hb := hg b x y ⟨ox, bx⟩ ⟨oy, by'⟩ xy
    rw [sub_eq_iff_eq_add] at ha hb
    dsimp [val]
    rw [← hf a b x y ab ax ay bx by' xy, ha, hb]
    abel
  have pick : ∀ a b, ∃ x, R a b → Common R o a b x := by
    intro a b
    by_cases ab : R a b
    · obtain ⟨x, hx, _⟩ := C.three a b b ab ab (C.refl b)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨o, fun h => (ab h).elim⟩
  choose t ht using pick
  let l (a b : V) := val a b (t a b)
  have read (a b x : V) (ab : R a b) (hx : Common R o a b x) : l a b = val a b x := by
    obtain ⟨z, hz, ut, ux⟩ := C.two a b ab _ _ (ht a b ab) hx
    exact (edge _ _ _ _ ab (ht a b ab) hz ut).trans (edge _ _ _ _ ab hx hz ux).symm
  refine ⟨l, ?_, ?_⟩
  · intro a b ab
    obtain ⟨x, ⟨ox, ax, bx⟩, _⟩ := C.three a b b ab ab (C.refl b)
    rw [read a b x ab ⟨ox, ax, bx⟩, read b a x (C.sym ab) ⟨ox, bx, ax⟩]
    dsimp [val]
    rw [sk _ _ _ ab ax bx]
    abel
  · intro a b c ab ac bc
    obtain ⟨x, ⟨ox, ax, bx⟩, cx⟩ := C.three a b c ab ac bc
    rw [read a b x ab ⟨ox, ax, bx⟩, read a c x ac ⟨ox, ax, cx⟩,
      read b c x bc ⟨ox, bx, cx⟩, ← hf a b c x ab ac ax bc bx cx]
    dsimp [val]
    abel

end BeilinsonSoule.RulingLinks

#print axioms BeilinsonSoule.RulingLinks.exactOne
#print axioms BeilinsonSoule.RulingLinks.exactTwo
