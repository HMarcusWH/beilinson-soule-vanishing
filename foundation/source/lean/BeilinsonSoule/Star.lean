module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Abel

/-!
Coordinate theorem for the family of pencils obtained by switching every
marked triple at one root.  Q indexes marked quartets, S marked triples,
R root triples and U satellite triples with at least two auxiliary fibres.
The four positions of a quartet are numbered from zero.  All signs in the
one-auxiliary rows have been absorbed using the relevant double deletion.
-/

@[expose] public section

namespace BeilinsonSoule.Star

variable {R S Q U A : Type*} [DecidableEq S] [DecidableEq R]
  [Fintype Q] [Fintype S] [AddCommGroup A]

structure Diagram (R S Q : Type*) where
  root : S → R
  face : Q → Fin 4 → S

/-- Only off-diagonal entries of `one` are used. -/
structure Coeff (R S Q U A : Type*) where
  base : R → A
  secondary : S → A
  one : Q → Fin 4 → Fin 4 → A
  mixed : U → A

/-- Sign from omitting a row i, then the last position in the remaining four. -/
def sign (i : Fin 4) (x : A) : A := if i.val % 2 = 0 then -x else x

/-- Use a different retained position to read one of the three rows. -/
def next (i : Fin 4) : Fin 4 := if i = 0 then 1 else 0

@[simp] theorem next_ne (i : Fin 4) : next i ≠ i := by
  by_cases e : i = 0
  · simp [next, e]
  · simp [next, e, Ne.symm e]

def corner (z : Coeff R S Q U A) (q : Q) (i : Fin 4) := z.one q i (next i)

def leaf (D : Diagram R S Q) (a : Q → Fin 4 → A) (s : S) : A :=
  ∑ qi : Q × Fin 4, if D.face qi.1 qi.2 = s then sign qi.2 (a qi.1 qi.2) else 0

def parent (D : Diagram R S Q) (v : S → A) (r : R) : A :=
  -∑ s, if D.root s = r then v s else 0

/-- These are the surviving equations after reading the singleton switch
rows, the two types of deletion rows and the two types of shared switches. -/
structure Closed (D : Diagram R S Q) (z : Coeff R S Q U A) : Prop where
  single : ∀ u, z.mixed u = 0
  along : ∀ q i j k, j ≠ i → k ≠ i → z.one q i j = z.one q i k
  across : ∀ q i j, i ≠ j → z.one q i j = z.one q j i
  deletion : ∀ s, z.secondary s = leaf D (corner z) s
  switched : ∀ r, z.base r = parent D z.secondary r

def Realizes (D : Diagram R S Q) (z : Coeff R S Q U A) (w : Q → A) : Prop :=
  (∀ q i j, j ≠ i → z.one q i j = w q) ∧
  (∀ u, z.mixed u = 0) ∧
  (∀ s, z.secondary s = leaf D (fun q _ => w q) s) ∧
  (∀ r, z.base r = parent D (leaf D (fun q _ => w q)) r)

theorem all_corners {D : Diagram R S Q} {z : Coeff R S Q U A} (hz : Closed D z)
    (q : Q) (i j : Fin 4) : corner z q i = corner z q j := by
  by_cases h : i = j
  · rw [h]
  exact (hz.along q i _ j (next_ne i) (Ne.symm h)).trans
    ((hz.across q i j h).trans (hz.along q j i _ h (next_ne j)))

/-- The witness uses the same coefficient for all four secondary pencils
of the marked quartet. All its other coefficients are forced. -/
theorem fill (D : Diagram R S Q) (z : Coeff R S Q U A) (hz : Closed D z) :
    ∃! w : Q → A, Realizes D z w := by
  let w (q : Q) := corner z q 0
  have ha : corner z = fun q _ => w q := funext fun q => funext fun i => all_corners hz q i 0
  have he : z.secondary = leaf D (fun q _ => w q) := by
    rw [← ha]
    exact funext hz.deletion
  refine ⟨w, ⟨?_, hz.single, congrFun he, ?_⟩, ?_⟩
  · intro q i j h
    exact (hz.along q i j _ h (next_ne i)).trans (all_corners hz q i 0)
  · intro r
    rw [hz.switched r, he]
  · intro v hv
    funext q
    exact (hv.1 q 0 _ (next_ne 0)).symm

theorem closed_of_realizes (D : Diagram R S Q) (z : Coeff R S Q U A)
    (w : Q → A) (hw : Realizes D z w) : Closed D z := by
  obtain ⟨h, hm, hs, hr⟩ := hw
  have he : corner z = fun q _ => w q := funext fun q => funext fun i => h q i _ (next_ne i)
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · intro q i j k a b
    rw [h q i j a, h q i k b]
  · intro q i j a
    rw [h q i j (Ne.symm a), h q j i a]
  · intro s
    rw [he, hs]
  · intro r
    rw [funext hs, hr]

end BeilinsonSoule.Star

#print axioms BeilinsonSoule.Star.fill
#print axioms BeilinsonSoule.Star.closed_of_realizes
