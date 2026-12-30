module

public import BeilinsonSoule.PathTurns

/-!
Two copies of a word in the signed tensor product. Appending a letter to
the first copy crosses every letter in the second. A label can act either
by the normalized sum or by the normalized product. Its output alphabet
may have repetitions, with independent choices on the two duplicates.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Unshuffle

variable {F α β γ : Type*} [Field F]

structure Scale (F : Type*) [Field F] where
  s : F
  k : F
  double : s * s + s * s = 1
  square : k * k = -1

structure Law (f : List α → F) : Prop where
  turn : ∀ a t, f (a :: t) = -f (t ++ [a])
  drop : ∀ u a t, f (u ++ [a, a] ++ t) = f (u ++ t)
  odd : ∀ w : List α, w.length % 2 = 1 → f w = 0

def sign (F : Type*) [Field F] (u : List α) : F := (-1 : F) ^ u.length

@[simp] theorem sign_nil : sign F ([] : List α) = 1 := by simp [sign]

@[simp] theorem sign_cons (x : α) (u : List α) : sign F (x :: u) = -sign F u := by
  simp [sign, pow_succ]

@[simp] theorem sign_push (x : α) (u : List α) : sign F (u ++ [x]) = -sign F u := by
  simp [sign, pow_succ]

theorem sign_mul (u : List α) : sign F u * sign F u = 1 := by
  simp [sign, ← mul_pow]

theorem rotate {f : List α → F} (h : ∀ a t, f (a :: t) = -f (t ++ [a]))
    (u v : List α) : f (u ++ v) = sign F u * f (v ++ u) := by
  induction u generalizing v with
  | nil => simp
  | cons a t ih =>
    rw [List.cons_append, h, List.append_assoc, ih]
    simp

theorem parity {f : List α → F} [CharZero F] (h : ∀ a t, f (a :: t) = -f (t ++ [a]))
    (w : List α) (hw : w.length % 2 = 1) : f w = 0 := by
  have e := rotate h w []
  have neg : sign F w = -1 := by
    unfold sign
    rw [show w.length = 2 * (w.length / 2) + 1 by omega, pow_succ, pow_mul]
    simp
  simp only [List.append_nil, List.nil_append, neg, neg_one_mul] at e
  have q : (2 : F) * f w = 0 := by rw [two_mul, ← sub_neg_eq_add, ← e, sub_self]
  exact (mul_eq_zero.mp q).resolve_left two_ne_zero

abbrev Pair (α F : Type*) := List α → List α → F

def base (f : List α → F) : Pair α F := fun u v => f (u ++ v)

/-- False selects addition. True selects multiplication. -/
def act (c : Scale F) (a : α) (b : Bool) (g : Pair α F) : Pair α F :=
  if b then fun u v => c.k * sign F v * g (u ++ [a]) (v ++ [a])
  else fun u v => c.s * (sign F v * g (u ++ [a]) v + g u (v ++ [a]))

def front (c : Scale F) (a : α) (b : Bool) (g : Pair α F) : Pair α F :=
  if b then fun u v => c.k * sign F u * g (a :: u) (a :: v)
  else fun u v => c.s * (g (a :: u) v + sign F u * g u (a :: v))

variable (c : Scale F)

theorem commute (a x : α) (b y : Bool) (g : Pair α F) :
    front c a b (act c x y g) = act c x y (front c a b g) := by
  funext u v
  cases b <;> cases y <;> simp only [front, act, Bool.false_eq_true, ite_false, ite_true,
    sign_push, sign_cons, List.cons_append] <;> ring

theorem start (a : α) (b : Bool) (g : Pair α F) :
    act c a b g [] [] = front c a b g [] [] := by
  cases b <;> simp [front, act]

theorem parityMatch {f : List α → F} (h : Law f) (u v : List α) :
    sign F u * f (u ++ v) = sign F v * f (u ++ v) := by
  by_cases hw : (u ++ v).length % 2 = 1
  · simp [h.odd _ hw]
  have r : sign F (u ++ v) = 1 := by
    unfold sign
    rw [show (u ++ v).length = 2 * ((u ++ v).length / 2) by omega, pow_mul]
    simp
  have t := congrArg (· * sign F v) r
  have s : sign F (u ++ v) = sign F u * sign F v := by simp [sign, pow_add]
  rw [s, mul_assoc, sign_mul, mul_one, one_mul] at t
  rw [t]

theorem twist {f : List α → F} (h : Law f) (a : α) (b : Bool) :
    front c a b (base f) = -act c a b (base f) := by
  funext u v
  cases b
  · simp [front, act, base, h.turn, parityMatch h u (a :: v)]
    ring
  · have e := parityMatch h u (a :: (v ++ [a]))
    simp only [sign_cons, sign_push, neg_neg] at e
    simp [front, act, base, h.turn, mul_assoc, e]


def Reduced (g : Pair α F) : Prop :=
  ∀ (u v t : List α) (a : α),
    g (u ++ [a, a] ++ t) v = g (u ++ t) v ∧
    g u (v ++ [a, a] ++ t) = g u (v ++ t)

theorem baseRed {f : List α → F} (h : Law f) : Reduced (base f) := by
  intro u v t a
  exact ⟨by simpa [base, List.append_assoc] using h.drop u a (t ++ v),
    by simpa [base, List.append_assoc] using h.drop (u ++ v) a t⟩

theorem actRed {g : Pair α F} (h : Reduced g) (x : α) (b : Bool) :
    Reduced (act c x b g) := by
  intro u v t a
  have P (u v t : List α) := (h u v t a).1
  have Q (u v t : List α) := (h u v t a).2
  have S : sign F (v ++ [a, a] ++ t) = sign F (v ++ t) := by
    simp [sign, pow_add]
  cases b <;> simp only [act, Bool.false_eq_true, ite_false, ite_true, S,
    List.append_assoc (u ++ [a,a]) t, List.append_assoc (v ++ [a,a]) t,
    List.append_assoc u t, List.append_assoc v t, P, Q, and_self]

theorem square {g : Pair α F} (h : Reduced g) (a : α) (b : Bool) :
    act c a b (act c a b g) = g := by
  funext u v
  have P (u v : List α) : g (u ++ [a,a]) v = g u v := by
    simpa using (h u v [] a).1
  have Q (u v : List α) : g u (v ++ [a,a]) = g u v := by
    simpa using (h u v [] a).2
  have d := sign_mul (F := F) v
  cases b
  · simp [act, P, Q]
    calc
      _ = (c.s * c.s + c.s * c.s * (sign F v * sign F v)) * g u v := by ring
      _ = _ := by rw [d, mul_one, c.double, one_mul]
  · simp [act, P, Q]
    calc
      _ = -(c.k * c.k) * (sign F v * sign F v) * g u v := by ring
      _ = _ := by rw [d, c.square]; simp

variable (l : β → α) (b : β → Bool)

def walk (g : Pair α F) : List β → Pair α F
  | [] => g
  | a :: w => act c (l a) (b a) (walk g w)

def out (f : List α → F) (w : List β) : F := walk c l b (base f) w [] []

theorem walkApp (g : Pair α F) (u v : List β) :
    walk c l b g (u ++ v) = walk c l b (walk c l b g v) u := by
  induction u <;> simp [walk, *]

theorem walkRed {g : Pair α F} (h : Reduced g) (w : List β) :
    Reduced (walk c l b g w) := by
  induction w with
  | nil => exact h
  | cons a t ih => exact actRed c ih _ _

theorem walkNeg (g : Pair α F) (w : List β) :
    walk c l b (-g) w = -walk c l b g w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [walk, walk, ih]
    funext u v
    cases b a <;> simp [act]
    ring

theorem frontWalk (a : α) (z : Bool) (g : Pair α F) (w : List β) :
    front c a z (walk c l b g w) = walk c l b (front c a z g) w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [walk, commute, ih, walk]

theorem outTurn {f : List α → F} (h : Law f) (a : β) (w : List β) :
    out c l b f (a :: w) = -out c l b f (w ++ [a]) := by
  unfold out
  rw [walk, start, frontWalk, twist c h, walkNeg, walkApp]
  rfl

theorem outDrop {f : List α → F} (h : Law f) (u : List β) (a : β) (w : List β) :
    out c l b f (u ++ [a,a] ++ w) = out c l b f (u ++ w) := by
  unfold out
  rw [List.append_assoc, walkApp, walkApp _ _ _ _ u w, List.cons_append, List.cons_append,
    List.nil_append, walk, walk, square c (walkRed c l b (baseRed h) w)]

theorem output [CharZero F] {f : List α → F} (h : Law f) : Law (out c l b f) :=
  ⟨outTurn c l b h, outDrop c l b h, parity (outTurn c l b h)⟩

theorem walkMap (g : Pair α F) (z : γ → β) (w : List γ) :
    walk c l b g (w.map z) = walk c (l ∘ z) (b ∘ z) g w := by
  induction w <;> simp [walk, *]

theorem walkPull (g : Pair α F) (u v : List β) (w : List β) :
    walk c id b (fun x y => g (x.map l) (y.map l)) w u v =
    walk c l b g w (u.map l) (v.map l) := by
  induction w generalizing u v with
  | nil => rfl
  | cons x w ih =>
    cases h : b x <;> simp [walk, act, ih, h, sign]

theorem natural (f : List α → F) (w : List β) :
    out c id b (fun t => f (t.map l)) w = out c l b f w := by
  have e : base (fun t => f (t.map l)) =
      (fun x y => base f (x.map l) (y.map l)) := by
    funext x y
    simp [base]
  unfold out
  rw [e, walkPull]
  rfl

theorem scalar (f g : List α → F) (x : F) (w : List β) :
    out c l b (fun t => x * f t + g t) w =
      x * out c l b f w + out c l b g w := by
  suffices ∀ u v, walk c l b (base (fun t => x * f t + g t)) w u v =
      x * walk c l b (base f) w u v + walk c l b (base g) w u v from this [] []
  induction w with
  | nil => exact fun _ _ => rfl
  | cons a t ih =>
    intro u v
    cases h : b a <;> simp only [walk, act, h, ite_true, Bool.false_eq_true, ite_false, ih] <;> ring

def sumOp (f : List α → F) := out c id (fun _ => false) f

def prodOp (f : List α → F) := out c id (fun _ => true) f

theorem paired (g : Pair α F) (w u v : List α) (hw : w.length % 2 = 0) :
    walk c id (fun _ => true) g w u v = g (u ++ w) (v ++ w) := by
  induction w using List.twoStepInduction generalizing u v with
  | nil => simp [walk]
  | singleton a => simp at hw
  | cons_cons a b t ih =>
    have ht : t.length % 2 = 0 := by simp at hw; omega
    simp only [walk, act, ite_true, id_eq, sign_push, ih _ _ ht,
      List.append_assoc, List.singleton_append]
    calc
      _ = -(c.k * c.k) * (sign F v * sign F v) * g (u ++ a :: b :: t)
          (v ++ a :: b :: t) := by ring
      _ = _ := by rw [sign_mul, c.square]; simp

theorem adams [CharZero F] {f : List α → F} (h : Law f) (w : List α) :
    prodOp c f w = f (w ++ w) := by
  by_cases hw : w.length % 2 = 0
  · simpa [prodOp, out, base] using paired c (base f) w [] [] hw
  have hw' : w.length % 2 = 1 := by omega
  have neg : sign F w = -1 := by
    unfold sign
    rw [show w.length = 2 * (w.length / 2) + 1 by omega, pow_succ, pow_mul]
    simp
  have e := rotate h.turn w w
  rw [neg, neg_one_mul] at e
  have q : (2 : F) * f (w ++ w) = 0 := by
    rw [two_mul, ← sub_neg_eq_add, ← e, sub_self]
  rw [prodOp, (output c id (fun _ => true) h).odd w hw',
    (mul_eq_zero.mp q).resolve_left two_ne_zero]

end BeilinsonSoule.Unshuffle
