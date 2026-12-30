module

public import BeilinsonSoule.BarChains

/-!
Concatenation with the sign determined by the length of the first factor.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar

variable {X Y : Type*}

def join : Chain X →ₗ[ℚ] Chain X →ₗ[ℚ] Chain X :=
  extend (fun w => extend (fun v => b (w ++ v)))

def finish (v : Chain X) : Chain X →ₗ[ℚ] Chain X where
  toFun z := join z v
  map_add' x y := by rw [map_add, LinearMap.add_apply]
  map_smul' c z := by rw [map_smul, LinearMap.smul_apply]; rfl

@[simp] theorem finish_apply (v z : Chain X) : finish v z = join z v := rfl

@[simp] theorem join_b (w v : List X) : join (b w) (b v) = b (w++v) := by
  rw [join, eval, eval]

theorem join_first (z : Chain X) : join (b []) z = z := by
  apply on_words (join (b [])) LinearMap.id _ z
  intro w
  simp

theorem join_head (x : X) (z v : Chain X) : join (head x z) v = head x (join z v) := by
  apply on_words ((finish v).comp (head x)) ((head x).comp (finish v)) _ z
  intro w
  change join (head x (b w)) v = head x (join (b w) v)
  rw [head_b]
  apply on_words (join (b (x::w))) ((head x).comp (join (b w))) _ v
  intro u
  simp

theorem join_len {i j : ℕ} {u v : Chain X} (a : Len i u) (b' : Len j v) :
    Len (i+j) (join u v) := by
  refine a.bind (finish v) ?_
  intro w hw
  change Len (i+j) (join (b w) v)
  refine b'.bind (join (b w)) ?_
  intro z hz
  rw [join_b]
  exact over_b ((List.length_append).trans (congrArg₂ Nat.add hw hz))

theorem push_join (f : X → Y) (u v : Chain X) :
    push f (join u v) = join (push f u) (push f v) := by
  apply on_words ((push f).comp (finish v)) ((finish (push f v)).comp (push f)) _ u
  intro w
  change push f (join (b w) v) = join (push f (b w)) (push f v)
  rw [push_b]
  apply on_words ((push f).comp (join (b w))) ((join (b (w.map f))).comp (push f)) _ v
  intro z
  simp

def sign (n : ℕ) : ℚ := (-1)^n

@[simp] theorem sign_zero : sign 0 = 1 := pow_zero _

@[simp] theorem sign_next (n : ℕ) : sign (n+1) = -sign n := by simp [sign, pow_succ]

theorem sign_pair (n : ℕ) {M : Type*} [AddCommGroup M] [Module ℚ M] (z : M) :
    sign n • sign n • z = z := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sign_next, neg_smul, smul_neg, neg_neg, ih]

theorem faces_join (w : List X) (v : Chain X) :
    d (join (b w) v) = join (faces w) v + sign w.length • join (b w) (d v) := by
  induction w with
  | nil => simp [join_first, faces]
  | cons x w ih =>
    rw [← head_b, join_head, d_head, ih, faces, map_sub, LinearMap.sub_apply,
      join_head, join_head, List.length_cons, sign_next, neg_smul, map_add, map_smul]
    abel

theorem d_join {i : ℕ} {u : Chain X} (h : Len i u) (v : Chain X) :
    d (join u v) = join (d u) v + sign i • join u (d v) := by
  suffices e : (d.comp (finish v)) u = (((finish v).comp d) + sign i • finish (d v)) u by
    simpa using e
  refine h.ext _ _ ?_
  intro w hw
  change d (join (b w) v) = join (d (b w)) v + sign i • join (b w) (d v)
  rw [d_b, ← hw, faces_join]

end BeilinsonSoule.Bar
