namespace RE2.ConditionInstance
set_option maxHeartbeats 8000000
abbrev State := Fin 4
def data : List (List Int) := [[0, 0, 0, 0], [0, 0, 0, 0], [1, -36, 0, 0], [0, 36, 0, 0]]
def d (i j : State) := ((data[i.val]?).getD [])[j.val]?.getD (0 : Int)
def degree (i : State) := (([0, 0, 1, 1] : List Int)[i.val]?).getD 0
def height (i : State) := (([1, 1, 0, 0] : List Nat)[i.val]?).getD 0
def bound : Nat := 1

theorem square : ∀ i j : State, (List.ofFn (fun k : State => d i k * d k j)).sum = 0 := by
  decide
theorem covers : ∀ i j : State, d j i ≠ 0 → degree j = degree i + 1 ∧ height j < height i := by
  decide
theorem bounded : ∀ i : State, height i ≤ bound := by decide

theorem length_bound (p : Nat → State) (k : Nat)
    (edges : ∀ i, i < k → d (p (i+1)) (p i) ≠ 0) : height (p k) + k ≤ height (p 0) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have prev := ih fun i h => edges i (by omega)
    have step := (covers _ _ (edges k (by omega))).2
    omega

theorem no_long_chain (p : Nat → State) :
    ¬ (∀ i, i < bound+1 → d (p (i+1)) (p i) ≠ 0) := by
  intro edges
  have a := length_bound p _ edges
  have b := bounded (p 0)
  omega
end RE2.ConditionInstance
