module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose

/-!
Extending a partial additive law on multiplicative labels. In the
application, F is the class of a label modulo all triangle relations.
-/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.LabelExtension

variable {G E V : Type} [CommGroup G] [CommGroup E] [AddCommGroup V]

def Enough (ok : G → Prop) : Prop :=
  ∀ x y z : G, ∃ t, ok t ∧ ok (x*t) ∧ ok (y*t) ∧ ok (z*t)

theorem enough_residue [Infinite E] (r : G →* E) (hr : Function.Surjective r) :
    Enough (fun a => r a ≠ 1) := by
  classical
  intro x y z
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset ({1,(r x)⁻¹,(r y)⁻¹,(r z)⁻¹} : Finset E)
  obtain ⟨t,rfl⟩ := hr w
  simp at hw
  refine ⟨t,hw.1,?_,?_,?_⟩
  · dsimp only
    rw [map_mul]
    intro h
    exact hw.2.1 (by rw [← one_mul (r t), ← inv_mul_cancel (r x), mul_assoc, h, mul_one])
  · dsimp only
    rw [map_mul]
    intro h
    exact hw.2.2.1 (by rw [← one_mul (r t), ← inv_mul_cancel (r y), mul_assoc, h, mul_one])
  · dsimp only
    rw [map_mul]
    intro h
    exact hw.2.2.2 (by rw [← one_mul (r t), ← inv_mul_cancel (r z), mul_assoc, h, mul_one])

variable {ok : G → Prop} (rich : Enough ok) (F : G → V)

def Rule (p : G → Prop) (f : G → V) : Prop :=
  ∀ a b, p a → p b → p (a*b) → f (a*b) = f a + f b

def Extends (p : G → Prop) (f h : G → V) :=
  (∀ a, p a → h a = f a) ∧ (∀ x y, h (x*y) = h x + h y)

theorem step (h : Rule ok F) (x a t : G) (ha : ok a) (hxa : ok (x*a))
    (ht : ok t) (hxt : ok (x*t)) (hta : ok (a⁻¹*t)) :
    F (x*a) - F a = F (x*t) - F t := by
  have e1 : a*(a⁻¹*t) = t := mul_inv_cancel_left a t
  have e2 : (x*a)*(a⁻¹*t) = x*t := by rw [mul_assoc, e1]
  have e3 := h _ _ ha hta (e1.symm ▸ ht)
  have e4 := h _ _ hxa hta (e2.symm ▸ hxt)
  rw [e1] at e3
  rw [e2] at e4
  rw [e3,e4]
  abel

include rich

theorem independence (h : Rule ok F) (x a b : G)
    (ha : ok a) (hxa : ok (x*a)) (hb : ok b) (hxb : ok (x*b)) :
    F (x*a) - F a = F (x*b) - F b := by
  obtain ⟨t,ht,hxt,hta,htb⟩ := rich x a⁻¹ b⁻¹
  exact (step F h x a t ha hxa ht hxt hta).trans (step F h x b t hb hxb ht hxt htb).symm

theorem extension (h : Rule ok F) : ∃ f, Extends ok F f := by
  have hi : ∀ x, ∃ t, ok t ∧ ok (x*t) := fun x => by
    obtain ⟨t,h₁,h₂,_,_⟩ := rich x x x
    exact ⟨t,h₁,h₂⟩
  choose t ht hxt using hi
  let f := fun x => F (x*t x) - F (t x)
  have hf (x a : G) (ha : ok a) (hxa : ok (x*a)) : f x = F (x*a) - F a :=
    independence rich F h _ _ _ (ht x) (hxt x) ha hxa
  refine ⟨f,?_,?_⟩
  · intro a ha
    unfold f
    rw [h _ _ ha (ht a) (hxt a), add_sub_cancel_right]
  · intro x y
    obtain ⟨a,ha,hya,hxya,_⟩ := rich y (x*y) y
    rw [hf (x*y) a ha hxya, hf x (y*a) hya (by rwa [← mul_assoc]), hf y a ha hya, mul_assoc]
    abel

theorem unique (f g : G → V) (hf : Extends ok F f) (hg : Extends ok F g) : f = g := by
  funext x
  obtain ⟨a,ha,hxa,_,_⟩ := rich x x x
  have he := (hf.1 _ hxa).trans (hg.1 _ hxa).symm
  rw [hf.2, hg.2, hf.1 a ha, hg.1 a ha] at he
  exact add_right_cancel he

omit rich in
theorem add_list (f : G → V) (hf : Extends ok F f)
    (xs : List G) (hxs : ∀ a ∈ xs, ok a) : (xs.map F).sum = f xs.prod := by
  induction xs with
  | nil =>
    have e := hf.2 1 1
    rw [one_mul] at e
    simpa using (add_left_cancel ((add_zero (f 1)).trans e))
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, List.prod_cons, hf.2, hf.1 a (hxs a (by simp)),
      ih (fun y hy => hxs y (by simp [hy]))]

theorem relations (h : Rule ok F) (xs ys : List G)
    (hx : ∀ a ∈ xs, ok a) (hy : ∀ a ∈ ys, ok a) (he : xs.prod = ys.prod) :
    (xs.map F).sum = (ys.map F).sum := by
  obtain ⟨f,hf⟩ := extension rich F h
  rw [add_list F f hf xs hx, add_list F f hf ys hy, he]

end BeilinsonSoule.LabelExtension
