import Std
/- Coefficient-level statements. The geometry, proof of admissibility and existence of
   moves are separate mathematical obligations. All signs are absorbed into each entry. -/
namespace RE2Brief
structure Edge where
  input : Int
  vertical : Int
  lifted : Int
  leg : Int
  canCone : Bool

def prism (x : Edge) : Int := x.input + x.vertical - x.lifted
def cone (x : Edge) : Int := if x.canCone then x.lifted + x.leg else 0
def residual (x : Edge) : Int := if x.canCone then 0 else x.lifted + x.leg
def total (f : Edge → Int) (xs : List Edge) : Int := (xs.map f).sum

theorem localIdentity (x : Edge) :
    x.input + x.vertical + x.leg = prism x + cone x + residual x := by
  unfold prism cone residual
  split <;> omega

theorem supportIdentity (xs : List Edge) :
    total Edge.input xs + total Edge.vertical xs + total Edge.leg xs =
    total prism xs + total cone xs + total residual xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have h := localIdentity x
    unfold total at *
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem localized (xs : List Edge)
    (balance : total Edge.vertical xs = 0)
    (doubleDelete : total Edge.leg xs = 0) :
    total Edge.input xs - (total prism xs + total cone xs) = total residual xs := by
  have h := supportIdentity xs
  omega

theorem allGood (xs : List Edge) (compatible : ∀ x ∈ xs, x.canCone = true)
    (balance : total Edge.vertical xs = 0)
    (doubleDelete : total Edge.leg xs = 0) :
    total Edge.input xs = total prism xs + total cone xs := by
  have h := localized xs balance doubleDelete
  have r : total residual xs = 0 := by
    clear h balance doubleDelete
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hh := compatible x (by simp)
      have e := ih (fun y hy => compatible y (List.mem_cons_of_mem x hy))
      show total residual (x :: xs) = 0
      unfold total at *
      simp only [List.map_cons, List.sum_cons, e, Int.add_zero]
      simp [residual,hh]
  omega

-- Old means supported on the old switch columns. close records the row equations.
theorem attach {X W : Type} [Sub X] [Add W] (T : W → X) (old close : X → Prop)
    (remove : ∀ x w, close x → close (x - T w))
    (reconstruct : ∀ x w u, x - T w = T u → x = T (u + w))
    (earlier : ∀ y, old y → close y → ∃ u, y = T u)
    (relative : ∀ x, close x → ∃ w, old (x - T w)) :
    ∀ x, close x → ∃ u, x = T u := by
  intro x hx
  obtain ⟨w, hw⟩ := relative x hx
  obtain ⟨u, hu⟩ := earlier _ hw (remove x w hx)
  exact ⟨u+w,reconstruct x w u hu⟩

-- The full-rank lower bound is supplied by the disjoint-residues argument.
theorem translateGate (n r d : Nat) (lb : n * d ≤ r) (w : r < n) : d = 0 := by
  by_cases h : d = 0
  · exact h
  have le : n ≤ n*d := by
    have e := Nat.mul_le_mul_left n (show 1 ≤ d by omega)
    simpa using e
  omega
-- The equality holds coefficient by coefficient for every function on ordered
-- five-lists. In applications F is zero on formal faces that cancel before use.
def d5 {A : Type} (F : A → A → A → A → A → Int) (a b c d e f : A) : Int :=
  F b c d e f - F a c d e f + F a b d e f -
  F a b c e f + F a b c d f - F a b c d e

theorem bypass {A : Type} (F : A → A → A → A → A → Int)
    (a b c d e u v : A) :
    d5 F a b c d e u - d5 F a b c d e v =
      -d5 F b c d e u v + d5 F a c d e u v - d5 F a b d e u v +
       d5 F a b c e u v - d5 F a b c d u v := by
  unfold d5
  omega

-- For a chosen sixth point, replace one central list by its five alternates
-- plus a boundary. This is a formal face identity only.
theorem replaceOne {A : Type} (F : A → A → A → A → A → Int)
    (p a b c d e : A) :
    F a b c d e = d5 F p a b c d e +
      (F p b c d e - F p a c d e + F p a b d e -
       F p a b c e + F p a b c d) := by
  unfold d5
  omega

#print axioms bypass
#print axioms replaceOne

#print axioms localized
#print axioms allGood
#print axioms attach
#print axioms translateGate
end RE2Brief
