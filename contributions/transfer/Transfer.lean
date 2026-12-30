import Std
/-!
Self-contained algebra for three obstruction tests.
Uses only the additive part of rational linear algebra. No geometric or K-theory
axioms are introduced. The interpretations below are in the accompanying note.
-/
namespace Transfer
variable {V W U : Type} [Lean.Grind.IntModule V] [Lean.Grind.IntModule W]

/-- Every equal-boundary pair can be corrected to a pair of cycles with the
same difference iff the common boundary has a single simultaneous lift. -/
theorem commonLift_iff (d : V → W) (A N : V → Prop)
    (hd : ∀ a b, d (a - b) = d a - d b)
    (ha : ∀ a b, A a → A b → A (a - b))
    (hn : ∀ a b, N a → N b → N (a - b)) (a b : V) (x : A a) (y : N b) (e : d a = d b) :
    (∃ t, A t ∧ N t ∧ d t = d a) ↔
    (∃ u v, A u ∧ N v ∧ d u = 0 ∧ d v = 0 ∧ a - b = u - v) := by
  constructor
  · rintro ⟨t, at', nt, ht⟩
    refine ⟨a - t, b - t, ha _ _ x at', hn _ _ y nt, ?_, ?_, ?_⟩
    · rw [hd, ht]; grind
    · rw [hd, ht, e]; grind
    · grind
  · rintro ⟨u, v, au, nv, hu, _, eq⟩
    have q : a - u = b - v := by grind
    refine ⟨a - u, ha _ _ x au, ?_, ?_⟩
    · rw [q]; exact hn _ _ y nv
    · rw [hd,hu]; grind

omit [Lean.Grind.IntModule V] [Lean.Grind.IntModule W] in
/-- Sufficient local correction when the chosen section respects both spaces.
For an affine cone only the first preservation is automatic. -/
theorem sharedSection (d : V → W) (A N : V → Prop) (s : W → V)
    (a b : V) (e : d a = d b) (ea : A (s (d a))) (eb : N (s (d b)))
    (hs : d (s (d a)) = d a) : ∃ t, A t ∧ N t ∧ d t = d a :=
  ⟨s (d a), ea, e.symm ▸ eb, hs⟩

/-- For a closed marked lift, test equality only after applying forget.
No injectivity hypothesis on forget, no choice of inverse. -/
theorem unmarked_iff {R : Type} [Lean.Grind.IntModule R] (rho : V → R) (delta : V → W) (theta : U → V)
    (hr : ∀ a b, rho (a - b) = rho a - rho b)
    (hd : ∀ a b, delta (a - b) = delta a - delta b)
    (hc : ∀ z, rho (theta z) = 0) (h : V) (hh : rho h = 0) :
    (∃ z, delta h = delta (theta z)) ↔
    ∃ z n, rho n = 0 ∧ delta n = 0 ∧ h = theta z + n := by
  constructor
  · rintro ⟨z,eq⟩
    refine ⟨z,h - theta z,?_,?_,?_⟩
    · rw [hr,hh,hc]; grind
    · rw [hd,eq]; grind
    · grind
  · rintro ⟨z,n,_,hn,eq⟩
    have e : h - theta z = n := by grind
    have f := hd h (theta z)
    rw [e,hn] at f
    exact ⟨z,by grind⟩

/-- Vanishing of an output by subtracting a known zero-output lift of
the same edge value, then applying the lower filtration step. -/
theorem lowerStep (f : V → W) (edge : V → U) (low high : V → Prop)
    (hf : ∀ x y, f (x - y) = f x - f y)
    (drop : ∀ x y, high x → high y → edge x = edge y → low (x - y))
    (done : ∀ x, low x → f x = 0)
    (matchEdge : ∀ x, high x → ∃ y, high y ∧ edge x = edge y ∧ f y = 0) :
    ∀ x, high x → f x = 0 := by
  intro x hx
  obtain ⟨y,hy,he,hfy⟩ := matchEdge x hx
  have h := done _ (drop x y hx hy he)
  rw [hf,hfy] at h
  grind

/-- Independent of finite dimension. A detector suffices if its kernel is
contained in the kernel of the output. -/
theorem factorOnRange (T : V → U) (f : V → W) (zero : U)
    (ht : ∀ x y, T x = T y → T (x - y) = zero)
    (hf : ∀ x y, f (x - y) = f x - f y)
    (hk : ∀ x, T x = zero → f x = 0) :
    ∃ g : U → W, ∀ x, g (T x) = f x := by
  classical
  let g := fun u => if h : ∃ x, T x = u then f (Classical.choose h) else 0
  refine ⟨g, ?_⟩
  intro x
  have h : ∃ y, T y = T x := ⟨x,rfl⟩
  simp only [g, dite_eq_left h]
  have z := hk _ (ht _ _ (Classical.choose_spec h))
  rw [hf] at z
  grind

#print axioms commonLift_iff
#print axioms sharedSection
#print axioms unmarked_iff
#print axioms lowerStep
#print axioms factorOnRange
/-- Uniform version. The left side is exactness of the sum of the two
cycle subspaces. The right side is a simultaneous lift of a shared boundary. -/
theorem sumCriterion (d : V → W) (A N : V → Prop)
    (hd : ∀ a b, d (a - b) = d a - d b)
    (ha : ∀ a b, A a → A b → A (a - b))
    (hn : ∀ a b, N a → N b → N (a - b)) :
    (∀ c, d c = 0 → (∃ a b, A a ∧ N b ∧ c = a - b) →
        ∃ u v, A u ∧ N v ∧ d u = 0 ∧ d v = 0 ∧ c = u - v) ↔
    (∀ z, (∃ a, A a ∧ d a = z) → (∃ b, N b ∧ d b = z) →
        ∃ t, A t ∧ N t ∧ d t = z) := by
  constructor
  · intro close z az bz
    obtain ⟨a,x,rfl⟩ := az
    obtain ⟨b,y,e⟩ := bz
    apply (commonLift_iff d A N hd ha hn a b x y e.symm).mpr
    exact close (a-b) (by rw [hd,e]; grind) ⟨a,b,x,y,rfl⟩
  · intro lift c hc dec
    obtain ⟨a,b,x,y,rfl⟩ := dec
    rw [hd] at hc
    have e : d a = d b := by grind
    exact (commonLift_iff d A N hd ha hn a b x y e).mp
      (lift (d a) ⟨a,x,rfl⟩ ⟨b,y,e.symm⟩)

/-- The simultaneous lift can be sought as a correction to ONE orbit
representative, provided it stays in N and its boundary is unchanged. -/
theorem correction_iff (d : V → W) (A N : V → Prop)
    (hd : ∀ a b, d (a - b) = d a - d b)
    (hn : ∀ a b, N a → N b → N (a - b))
    (b : V) (hb : N b) :
    (∃ t, A t ∧ N t ∧ d t = d b) ↔
    ∃ k, N k ∧ d k = 0 ∧ A (b - k) := by
  constructor
  · rintro ⟨t,xt,yt,e⟩
    refine ⟨b-t,hn _ _ hb yt,?_,?_⟩
    · rw [hd,e]; grind
    · rwa [show b-(b-t) = t by grind]
  · rintro ⟨k,yk,ek,f⟩
    refine ⟨b-k,f,hn _ _ hb yk,?_⟩
    rw [hd,ek]; grind

#print axioms sumCriterion
#print axioms correction_iff
end Transfer
