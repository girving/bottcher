module

public import Ray.Multibrot.Area
public import Ray.Multibrot.RayEqn
public import Series.Analysis.ContDiff
public import Series.Analysis.Small
public import Series.Series.Shift
public import Series.Series.Sqrt

/-!
# Power series computation of `pray` via `cascade`

I couldn't resist naming it `spray`, for `Series.spray` (`pray` is also one letter atop `ray`).
-/

@[expose] public section

open Function (uncurry)
open scoped Topology
variable {d n k f : ℕ} {m : WithTop ℕ∞} [d2 : Fact (2 ≤ d)]
variable {z p : ℂ}
local instance : Fact (2 ≤ 2) := ⟨by norm_num⟩

/-!
### Facts about `cascade`
-/

/-- Low-order derivatives of `cascade` -/
lemma iteratedDeriv_cascade (lt : k < d ^ n) :
    iteratedDeriv k (cascade d n) 0 = if k = 0 then 1 else 0 := by
  have ca := cascade_analytic (d := d) (n := n) (z := 0) (by simp)
  suffices h : iteratedDeriv k (cascade d n - 1) 0 = 0 by
    rwa [iteratedDeriv_sub, Pi.one_def, iteratedDeriv_const, sub_eq_zero] at h
    · exact ca.of_le le_top
    · exact contDiffAt_const
  refine iteratedDeriv_eq_zero_of_small ?_ ?_ lt
  · exact ((ca.sub contDiffAt_const).of_le le_top)
  · have h := (cascade_approx (d := d) (n := n)).norm_right
    simp only [norm_pow] at h
    simp only [sub_zero]
    exact h

/-- `cascade` is flat for `n ≠ 0` -/
lemma deriv_cascade (n0 : n ≠ 0) : deriv (cascade d n) 0 = 0 := by
  have lt : 1 < d ^ n := Nat.one_lt_pow n0 (by have := d2.elim; omega)
  simpa using iteratedDeriv_cascade lt

/-!
### Express `pray` in terms of `cascade` with high `n`, to get an equation for `pray`

TODO: We could use `k ≤ 2 ^ (n + 1) - 2` instead of `2 ^ n - 1` in `descent` with a bit more work,
which would save ~one iteration in the `descent` loop.
-/

/-- `descent z (pray 2 z) k n (k + 1) = pray 2 z`, expressing low-`n` cascade values via higher -/
noncomputable def descent (k n : ℕ) (z p : ℂ) (f : ℕ) : ℂ := match f with
  | 0 => cascade 2 n z
  | f + 1 =>
    if k < 2 ^ n then cascade 2 n z else
    Complex.sqrt (descent k (n + 1) z p f - z ^ (2 ^ (n + 1) - 1) * p)

/-- `descent` is monic -/
@[simp] lemma descent_zero : descent k n 0 p f = 1 := by
  induction' f with f h generalizing n
  · simp only [descent, cascade_z0]
  · simp only [descent]
    split_ifs with lt
    · simp only [cascade_z0]
    · rw [zero_pow]
      · simp [h]
      · simp [Nat.sub_eq_zero_iff_le]

/-- The key fact about `descent`, flexible fuel version -/
lemma descent_eq_cascade (fuel : k - n ≤ f) :
    ∀ᶠ z in 𝓝 0, descent k n z (pray 2 z) f = cascade 2 n z := by
  induction' f with f h generalizing n
  · simp only [descent, Filter.eventually_true]
  · simp only [descent, ite_eq_left_iff]
    have bo : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
    have r : ∀ᶠ z in 𝓝 0, 0 < (cascade 2 n z).re := by
      apply continuousAt_const.eventually_lt
      · exact Complex.continuous_re.continuousAt.comp (cascade_analytic (by simp)).continuousAt
      · simp only [cascade_z0, Complex.one_re, zero_lt_one]
    filter_upwards [h (n := n + 1) (by omega), bo.eventually_mem (by simp), r] with z h m r lt
    rw [h, cascade_succ m, add_sub_cancel_right, Complex.sqrt_sq r]

/-- The key fact about `descent`, specialized version -/
lemma descent_eq_pray : ∀ᶠ z in 𝓝 0, descent k 0 z (pray 2 z) k = pray 2 z := by
  have bo : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  filter_upwards [descent_eq_cascade (k := k) (n := 0) (f := k) (by omega),
    bo.eventually_mem (by simp)] with z e m
  simp only [e, cascade_zero m]

/-- `descent` is analytic -/
lemma contDiffAt_descent : ContDiffAt ℂ m (fun x : ℂ × ℂ ↦ descent k n x.1 x.2 f) (0, 1) := by
  induction' f with f h generalizing n
  · simp only [descent]
    exact ((cascade_analytic (by simp)).of_le le_top).comp _ contDiffAt_fst
  · simp only [descent]
    split_ifs with lt
    · exact ((cascade_analytic (by simp)).of_le le_top).comp _ contDiffAt_fst
    · refine (ContDiffAt.csqrt ?_).comp _ (h.sub (by fun_prop))
      simp only [descent_zero]
      rw [zero_pow]
      · simp
      · simp [Nat.sub_eq_zero_iff_le]

/-!
### The derivative of `descent`
-/

/-- The derivative of `descent` w.r.t. `p` -/
noncomputable def descent_p (k n : ℕ) (z p : ℂ) (f : ℕ) : ℂ := match f with
  | 0 => 0
  | f + 1 =>
    if k < 2 ^ n then 0 else
    (descent_p k (n + 1) z p f - z ^ (2 ^ (n + 1) - 1)) / (2 * descent k n z p (f + 1))

/-- `descent_p` vanishes at `z = 0` -/
@[simp] lemma descent_p_zero : descent_p k n 0 p f = 0 := by
  induction' f with f h generalizing n
  · simp only [descent_p]
  · have nz : 2 ^ (n + 1) - 1 ≠ 0 := by simp [Nat.sub_eq_zero_iff_le]
    simp only [descent_p, h, zero_pow nz, sub_self, zero_div, ite_self]

/-- The derivative of `descent` w.r.t. `p` is given by `descent_p` -/
lemma hasDerivAt_descent : ∀ᶠ q in 𝓝 (0,1),
    HasDerivAt (fun p ↦ descent k n q.1 p f) (descent_p k n q.1 q.2 f) q.2 := by
  induction' f with f h generalizing n
  · simp only [descent, descent_p, hasDerivAt_const, Filter.eventually_true]
  · simp only [descent, descent_p, mul_ite]
    split_ifs with lt
    · simp only [hasDerivAt_const, Filter.eventually_true]
    · have nz : 2 ^ (n + 1) - 1 ≠ 0 := by simp [Nat.sub_eq_zero_iff_le]
      have m : descent k (n + 1) 0 1 f - 0 ^ (2 ^ (n + 1) - 1) * 1 ∈ Complex.slitPlane := by
        simp only [descent_zero, zero_pow nz, mul_one, sub_zero, Complex.one_mem_slitPlane]
      have c : ContinuousAt (fun q : ℂ × ℂ ↦
          descent k (n + 1) q.1 q.2 f - q.1 ^ (2 ^ (n + 1) - 1) * q.2) (0,1) :=
        contDiffAt_descent (m := ⊤).continuousAt.sub (by fun_prop)
      filter_upwards [h, c.eventually_mem (Complex.isOpen_slitPlane.eventually_mem m)]
        with ⟨z,p⟩ h m
      exact (h.sub (hasDerivAt_const_mul _)).csqrt m

/-- `descent` is degenerate, which means `p - descent ... p f` will be nondegenerate -/
lemma deriv_descent : deriv (fun p ↦ descent k n 0 p f) 1 = 0 := by
  induction' f with f h generalizing n
  · simp only [descent_zero, deriv_const']
  · simp only [descent, cascade_z0, descent_zero]
    split_ifs with lt
    · simp only [deriv_const']
    · have nz : 2 ^ (n + 1) - 1 ≠ 0 := by simp [Nat.sub_eq_zero_iff_le]
      simp only [zero_pow nz, zero_mul, sub_zero, Complex.sqrt_one, deriv_const']

/-!
### The slope of `descent`, for interval Newton steps

The interval Newton step for `p - descent p = 0` needs the slope of `descent` between a point `a`
and an enclosure `b`, rather than its derivative. The slope of `sqrt ∘ g` is the slope of `g` over
`sqrt (g a) + sqrt (g b)`, so `descent_s` is `descent_p` with `2 * descent p` replaced by
`descent a + descent b`.
-/

/-- `dslope` of a constant -/
lemma dslope_const' {c a b : ℂ} : dslope (fun _ : ℂ ↦ c) a b = 0 := by
  by_cases ba : b = a
  · simp only [ba, dslope_same, deriv_const']
  · simp only [dslope_of_ne _ ba, slope_def_field, sub_self, zero_div]

/-- `dslope` of a difference -/
lemma dslope_fun_sub {f g : ℂ → ℂ} {a b : ℂ} (df : DifferentiableAt ℂ f a)
    (dg : DifferentiableAt ℂ g a) :
    dslope (fun p ↦ f p - g p) a b = dslope f a b - dslope g a b := by
  by_cases ba : b = a
  · simp only [ba, dslope_same]
    exact deriv_fun_sub df dg
  · simp only [dslope_of_ne _ ba, slope_def_field]
    ring

/-- `dslope` of a linear function -/
lemma dslope_const_mul {c a b : ℂ} : dslope (fun p : ℂ ↦ c * p) a b = c := by
  by_cases ba : b = a
  · simp only [ba, dslope_same]
    exact (hasDerivAt_const_mul c).deriv
  · have ne : b - a ≠ 0 := sub_ne_zero.mpr ba
    simp only [dslope_of_ne _ ba, slope_def_field]
    field_simp

/-- `dslope` of the identity -/
lemma dslope_id' {a b : ℂ} : dslope (fun p : ℂ ↦ p) a b = 1 := by
  simpa only [one_mul] using dslope_const_mul (c := 1) (a := a) (b := b)

/-- `dslope` of a square root -/
lemma dslope_csqrt {g : ℂ → ℂ} {a b : ℂ} (dg : DifferentiableAt ℂ g a)
    (ga : g a ∈ Complex.slitPlane) (ne : Complex.sqrt (g a) + Complex.sqrt (g b) ≠ 0) :
    dslope (fun p ↦ Complex.sqrt (g p)) a b =
      dslope g a b / (Complex.sqrt (g a) + Complex.sqrt (g b)) := by
  by_cases ba : b = a
  · simp only [ba, dslope_same]
    rw [(dg.hasDerivAt.csqrt ga).deriv, two_mul]
  · have ne' : b - a ≠ 0 := sub_ne_zero.mpr ba
    have ea := Complex.sq_sqrt (z := g a)
    have eb := Complex.sq_sqrt (z := g b)
    simp only [dslope_of_ne _ ba, slope_def_field]
    field_simp
    linear_combination eb - ea

/-- The slope of `descent` w.r.t. `p`, between `a` and `b` -/
noncomputable def descent_s (k n : ℕ) (z a b : ℂ) (f : ℕ) : ℂ := match f with
  | 0 => 0
  | f + 1 =>
    if k < 2 ^ n then 0 else
    (descent_s k (n + 1) z a b f - z ^ (2 ^ (n + 1) - 1)) /
      (descent k n z a (f + 1) + descent k n z b (f + 1))

/-- `descent` has no slope at `z = 0` -/
@[simp] lemma descent_s_zero {a b : ℂ} : descent_s k n 0 a b f = 0 := by
  induction' f with f h generalizing n
  · simp only [descent_s]
  · have nz : 2 ^ (n + 1) - 1 ≠ 0 := by simp [Nat.sub_eq_zero_iff_le]
    simp only [descent_s, h, zero_pow nz, sub_self, zero_div, ite_self]

/-- The slope of `descent` w.r.t. `p` is given by `descent_s` -/
lemma dslope_descent : ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (0,1,1),
    dslope (fun p ↦ descent k n q.1 p f) q.2.1 q.2.2 = descent_s k n q.1 q.2.1 q.2.2 f := by
  induction' f with f h generalizing n
  · simp only [descent, descent_s, dslope_const', Filter.eventually_true]
  · simp only [descent, descent_s]
    split_ifs with lt
    · simp only [dslope_const', Filter.eventually_true]
    · have nz : 2 ^ (n + 1) - 1 ≠ 0 := by simp [Nat.sub_eq_zero_iff_le]
      set g : ℂ × ℂ → ℂ := fun q ↦ descent k (n + 1) q.1 q.2 f - q.1 ^ (2 ^ (n + 1) - 1) * q.2
      have gc : ContinuousAt g (0,1) := contDiffAt_descent (m := ⊤).continuousAt.sub (by fun_prop)
      have g0 : g (0,1) = 1 := by simp only [g, descent_zero, zero_pow nz, zero_mul, sub_zero]
      have m : ∀ᶠ q in 𝓝 ((0 : ℂ), (1 : ℂ)), g q ∈ Complex.slitPlane :=
        gc.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp [g0]))
      have ca : ContinuousAt (fun q : ℂ × ℂ × ℂ ↦ (q.1, q.2.1)) (0,1,1) := by fun_prop
      have cb : ContinuousAt (fun q : ℂ × ℂ × ℂ ↦ (q.1, q.2.2)) (0,1,1) := by fun_prop
      have ta : Filter.Tendsto (fun q : ℂ × ℂ × ℂ ↦ (q.1, q.2.1)) (𝓝 (0,1,1)) (𝓝 (0,1)) := ca
      have tb : Filter.Tendsto (fun q : ℂ × ℂ × ℂ ↦ (q.1, q.2.2)) (𝓝 (0,1,1)) (𝓝 (0,1)) := cb
      have sc : ContinuousAt (fun q : ℂ × ℂ × ℂ ↦
          Complex.sqrt (g (q.1, q.2.1)) + Complex.sqrt (g (q.1, q.2.2))) (0,1,1) := by
        have s1 : ContinuousAt Complex.sqrt (g (0,1)) :=
          (ContDiffAt.csqrt (n := 0) (by simp [g0])).continuousAt
        exact (s1.comp_of_eq (gc.comp_of_eq ca rfl) rfl).add
          (s1.comp_of_eq (gc.comp_of_eq cb rfl) rfl)
      have s0 : Complex.sqrt (g (0,1)) + Complex.sqrt (g (0,1)) ≠ 0 := by simp [g0]
      filter_upwards [h (n := n + 1), ta.eventually m, ta.eventually (hasDerivAt_descent (k := k)
        (n := n + 1) (f := f)), sc.eventually_ne s0] with ⟨z,a,b⟩ h ma da ne
      simp only at h ma da ne ⊢
      have dg : DifferentiableAt ℂ (fun p ↦ g (z,p)) a :=
        da.differentiableAt.sub (by fun_prop)
      rw [dslope_csqrt (g := fun p ↦ g (z,p)) dg ma ne]
      simp only [g]
      rw [dslope_fun_sub da.differentiableAt (by fun_prop), dslope_const_mul, h]

/-!
### Series computation of `descent` and `descent_p`

Series square roots and inverses take proofs that their arguments approximate something monic, since
their Newton solves intersect enclosures. `descent` takes square roots of its own recursive results,
so we compute each result together with the proof that it approximates `descent` (`DescentGood`),
given that the argument approximates something (`DescentOk`).
-/

variable {α : Type} [SeriesScalar α] [ApproxSeries α ℂ] [Div2 α] [Div2Zero α] [ApproxDiv2 α ℂ]

/-- What `Series.descent` needs to know about its arguments -/
structure DescentOk (k n : ℕ) (p : Series α) (f : ℕ) : Prop where
  near : ∃ p' : ℂ → ℂ, approx p p'
  fuel : k - n ≤ f
  order : p.order ≤ k

/-- What `Series.descent` promises about its result -/
structure DescentGood (k n : ℕ) (p : Series α) (f : ℕ) (r : Series α × Series α) : Prop where
  order1 : r.1.order = p.order
  order2 : r.2.order = p.order
  approx1 : ∀ {p' : ℂ → ℂ}, approx p p' → approx r.1 (fun z ↦ descent k n z (p' z) f)
  approx2 : ∀ {p' : ℂ → ℂ}, approx p p' → approx r.2 (fun z ↦ descent_p k n z (p' z) f)

/-- What `Series.descent_s` needs to know about its arguments -/
structure DescentSOk (k n : ℕ) (m x : Series α) (f : ℕ) : Prop where
  near_m : ∃ m' : ℂ → ℂ, approx m m'
  near_x : ∃ x' : ℂ → ℂ, approx x x'
  fuel : k - n ≤ f
  order : x.order ≤ k

/-- What `Series.descent_s` promises about its result -/
structure DescentSGood (k n : ℕ) (m x : Series α) (f : ℕ) (r : Series α × Series α × Series α) :
    Prop where
  orders : m.order = x.order →
    r.1.order = x.order ∧ r.2.1.order = x.order ∧ r.2.2.order = x.order
  approxs : ∀ {m' x' : ℂ → ℂ}, approx m m' → approx x x' →
    approx r.1 (fun z ↦ descent k n z (m' z) f) ∧
    approx r.2.1 (fun z ↦ descent k n z (x' z) f) ∧
    approx r.2.2 (fun z ↦ descent_s k n z (m' z) (x' z) f)

/-- What the extension step for `pray` needs to know about its argument -/
structure PrayGood (k : ℕ) (p : Series α) : Prop where
  near : ∃ p' : ℂ → ℂ, approx p p'
  order : p.order ≤ k

omit [Div2 α] [Div2Zero α] [ApproxDiv2 α ℂ] in
@[approx] lemma approx_one_cascade (le : k ≤ 2 ^ n) :
    approx (.const 1 k : Series α) (cascade 2 n) := by
  intro i lt
  simp only [Series.order_const] at lt
  refine ⟨(cascade_analytic (by simp)).of_le le_top, ?_⟩
  simp only [Series.extend_const, ne_eq, series_coeff, iteratedDeriv_cascade (trans lt le),
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h <;> try omega
  all_goals simp_all

omit [Div2 α] [Div2Zero α] [ApproxDiv2 α ℂ] in
/-- `1 - d` has an inverse if `d` vanishes at `0` -/
lemma hasInv_one_sub {d : Series α} {d' : ℂ → ℂ} (ad : approx d d')
    (d0 : d' 0 = 0) : (.const 1 k - d : Series α).HasInv 1 :=
  .intro (y' := fun z ↦ 1 - d' z) (approx_sub Series.approx_one ad) (by simp [d0]) (by simp [d0])

section Descent

variable {p : Series α} {r : Series α × Series α}

omit [Div2 α] [Div2Zero α] [ApproxDiv2 α ℂ] in
lemma DescentOk.succ (h : DescentOk k n p (f + 1)) : DescentOk k (n + 1) p f := by
  obtain ⟨ap, fuel, order⟩ := h
  exact ⟨ap, by omega, order⟩

omit [Div2 α] [Div2Zero α] [ApproxDiv2 α ℂ] in
lemma DescentOk.order_le (h : DescentOk k n p f) : p.order ≤ 2 ^ n ∨ (f ≠ 0 ∧ ¬k < 2 ^ n) := by
  obtain ⟨_, fuel, order⟩ := h
  have := Nat.lt_two_pow_self (n := n)
  omega

omit [Div2 α] [Div2Zero α] [ApproxDiv2 α ℂ] in
/-- The base cases of `descent` -/
lemma DescentGood.base (h : DescentOk k n p f) (b : f = 0 ∨ k < 2 ^ n) :
    DescentGood k n p f (.const 1 p.order, .const 0 p.order) := by
  have le : p.order ≤ 2 ^ n := by
    have := h.order_le
    omega
  have d1 : ∀ z q, descent k n z q f = cascade 2 n z := by
    intro z q
    cases f with
    | zero => simp only [descent]
    | succ f => simp only [descent, b.resolve_left (by omega), ↓reduceIte]
  have d2 : ∀ z q, descent_p k n z q f = 0 := by
    intro z q
    cases f with
    | zero => simp only [descent_p]
    | succ f => simp only [descent_p, b.resolve_left (by omega), ↓reduceIte]
  refine ⟨by simp, by simp, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp only [d1]
    exact approx_one_cascade le
  · simp only [d2]
    exact Series.approx_zero

omit [Div2 α] [Div2Zero α] [ApproxDiv2 α ℂ] in
/-- The argument of the square root in `descent` is monic -/
lemma DescentGood.monic (g : DescentGood k (n + 1) p f r) (h : DescentOk k (n + 1) p f) :
    (r.1 - p <<< (2 ^ (n + 1) - 1)).Monic := by
  obtain ⟨⟨p', ap⟩, _, _⟩ := h
  refine ⟨fun z ↦ descent k (n + 1) z (p' z) f - z ^ (2 ^ (n + 1) - 1) * p' z,
    approx_sub (g.approx1 ap) (by approx), ?_⟩
  simp [Nat.sub_eq_zero_iff_le]

/-- The recursive case of `descent` -/
lemma DescentGood.step (g : DescentGood k (n + 1) p f r) (kn : ¬k < 2 ^ n)
    {h1 : (r.1 - p <<< (2 ^ (n + 1) - 1)).Monic}
    {h2 : ((r.1 - p <<< (2 ^ (n + 1) - 1)).sqrt h1).HasInv 1} :
    DescentGood k n p (f + 1) ((r.1 - p <<< (2 ^ (n + 1) - 1)).sqrt h1,
      div2 ((r.2 - (.const 1 p.order : Series α) <<< (2 ^ (n + 1) - 1)) *
        ((r.1 - p <<< (2 ^ (n + 1) - 1)).sqrt h1).inv 1 h2)) := by
  have a1 : ∀ {p' : ℂ → ℂ}, approx p p' →
      approx ((r.1 - p <<< (2 ^ (n + 1) - 1)).sqrt h1)
        (fun z ↦ descent k n z (p' z) (f + 1)) := by
    intro p' ap
    simp only [descent, kn, ↓reduceIte]
    refine Series.approx_sqrt ?_ (by simp [Nat.sub_eq_zero_iff_le])
    exact approx_sub (g.approx1 ap) (by approx)
  refine ⟨by simp [g.order1], by simp [g.order1, g.order2], a1, fun {p'} ap ↦ ?_⟩
  simp only [descent_p, kn, ↓reduceIte]
  simp only [div_eq_mul_inv, mul_inv, ← mul_assoc _ _⁻¹, mul_comm _ (2 : ℂ)⁻¹, mul_assoc _⁻¹]
  simp only [← div2_eq_mul]
  refine approx_div2 (approx_mul (approx_sub (g.approx2 ap) (by approx)) ?_)
  exact Series.approx_inv (a1 ap) (by simp) (by simp)

/-- `Series` computation of `descent` and `descent_p`, with the proof that it is one -/
def Series.descentAux (k n : ℕ) (p : Series α) (f : ℕ) (h : DescentOk k n p f) :
    {r : Series α × Series α // DescentGood k n p f r} :=
  match f, h with
  | 0, h => ⟨(.const 1 p.order, .const 0 p.order), .base h (.inl rfl)⟩
  | f + 1, h =>
    if kn : k < 2 ^ n then ⟨(.const 1 p.order, .const 0 p.order), .base h (.inr kn)⟩ else
    let s := 2 ^ (n + 1) - 1
    let r := p.descentAux k (n + 1) f h.succ
    let b := sqrt (r.1.1 - p <<< s) (r.2.monic h.succ)
    let db := div2 ((r.1.2 - (const 1 p.order : Series α) <<< s) *
      b.inv 1 (r.2.monic h.succ).hasInv_sqrt)
    ⟨(b, db), r.2.step kn⟩

/-- `Series` computation of `descent` and `descent_p` -/
def Series.descent (k n : ℕ) (p : Series α) (f : ℕ) (h : DescentOk k n p f) :
    Series α × Series α :=
  (p.descentAux k n f h).1

variable {h : DescentOk k n p f}

@[simp] lemma order_descent : (p.descent k n f h).1.order = p.order :=
  (p.descentAux k n f h).2.order1

@[simp] lemma order_descent_p : (p.descent k n f h).2.order = p.order :=
  (p.descentAux k n f h).2.order2

variable {p' : ℂ → ℂ}

@[approx] lemma approx_descent (ap : approx p p') :
    approx (p.descent k n f h).1 (fun z ↦ descent k n z (p' z) f) :=
  (p.descentAux k n f h).2.approx1 ap

@[approx] lemma approx_descent_p (ap : approx p p') :
    approx (p.descent k n f h).2 (fun z ↦ descent_p k n z (p' z) f) :=
  (p.descentAux k n f h).2.approx2 ap

end Descent

/-!
### Series computation of `descent_s`
-/

section DescentS

variable {m x : Series α} {r : Series α × Series α × Series α}

omit [Div2 α] [Div2Zero α] [ApproxDiv2 α ℂ] in
lemma DescentSOk.succ (h : DescentSOk k n m x (f + 1)) : DescentSOk k (n + 1) m x f := by
  obtain ⟨am, ax, fuel, order⟩ := h
  exact ⟨am, ax, by omega, order⟩

omit [Div2 α] [Div2Zero α] [ApproxDiv2 α ℂ] in
lemma DescentSOk.order_le (h : DescentSOk k n m x f) :
    x.order ≤ 2 ^ n ∨ (f ≠ 0 ∧ ¬k < 2 ^ n) := by
  obtain ⟨_, _, fuel, order⟩ := h
  have := Nat.lt_two_pow_self (n := n)
  omega

omit [Div2 α] [Div2Zero α] [ApproxDiv2 α ℂ] in
/-- The base cases of `descent_s` -/
lemma DescentSGood.base (h : DescentSOk k n m x f) (b : f = 0 ∨ k < 2 ^ n) :
    DescentSGood k n m x f (.const 1 x.order, .const 1 x.order, .const 0 x.order) := by
  have le : x.order ≤ 2 ^ n := by
    have := h.order_le
    omega
  have d1 : ∀ z q, descent k n z q f = cascade 2 n z := by
    intro z q
    cases f with
    | zero => simp only [descent]
    | succ f => simp only [descent, b.resolve_left (by omega), ↓reduceIte]
  have d2 : ∀ z a b, descent_s k n z a b f = 0 := by
    intro z a b
    cases f with
    | zero => simp only [descent_s]
    | succ f => simp only [descent_s, b.resolve_left (by omega), ↓reduceIte]
  refine ⟨by simp, fun _ _ ↦ ?_⟩
  have c := approx_one_cascade (α := α) le
  simp only [d1, d2]
  exact ⟨c, c, Series.approx_zero⟩

omit [Div2 α] [Div2Zero α] [ApproxDiv2 α ℂ] in
/-- The arguments of the square roots in `descent_s` are monic -/
lemma DescentSGood.monic (g : DescentSGood k (n + 1) m x f r) (h : DescentSOk k (n + 1) m x f) :
    (r.1 - m <<< (2 ^ (n + 1) - 1)).Monic ∧ (r.2.1 - x <<< (2 ^ (n + 1) - 1)).Monic := by
  obtain ⟨⟨m', am⟩, ⟨x', ax⟩, _, _⟩ := h
  obtain ⟨ha, hb, _⟩ := g.approxs am ax
  exact ⟨⟨fun z ↦ descent k (n + 1) z (m' z) f - z ^ (2 ^ (n + 1) - 1) * m' z,
      approx_sub ha (by approx), by simp [Nat.sub_eq_zero_iff_le]⟩,
    ⟨fun z ↦ descent k (n + 1) z (x' z) f - z ^ (2 ^ (n + 1) - 1) * x' z,
      approx_sub hb (by approx), by simp [Nat.sub_eq_zero_iff_le]⟩⟩

/-- The square roots in `descent_s` approximate `descent` -/
lemma DescentSGood.approx_sqrts {m' x' : ℂ → ℂ}
    (g : DescentSGood k (n + 1) m x f r) (am : approx m m') (ax : approx x x')
    {ha : (r.1 - m <<< (2 ^ (n + 1) - 1)).Monic} {hb : (r.2.1 - x <<< (2 ^ (n + 1) - 1)).Monic} :
    approx ((r.1 - m <<< (2 ^ (n + 1) - 1)).sqrt ha)
      (fun z ↦ (descent k (n + 1) z (m' z) f - z ^ (2 ^ (n + 1) - 1) * m' z).sqrt) ∧
    approx ((r.2.1 - x <<< (2 ^ (n + 1) - 1)).sqrt hb)
      (fun z ↦ (descent k (n + 1) z (x' z) f - z ^ (2 ^ (n + 1) - 1) * x' z).sqrt) := by
  obtain ⟨ga, gb, _⟩ := g.approxs am ax
  constructor
  · refine Series.approx_sqrt ?_ (by simp [Nat.sub_eq_zero_iff_le])
    exact approx_sub ga (by approx)
  · refine Series.approx_sqrt ?_ (by simp [Nat.sub_eq_zero_iff_le])
    exact approx_sub gb (by approx)

/-- The mean of the square roots in `descent_s` has an inverse -/
lemma DescentSGood.hasInv (g : DescentSGood k (n + 1) m x f r) (h : DescentSOk k (n + 1) m x f)
    {ha : (r.1 - m <<< (2 ^ (n + 1) - 1)).Monic} {hb : (r.2.1 - x <<< (2 ^ (n + 1) - 1)).Monic} :
    (div2 ((r.1 - m <<< (2 ^ (n + 1) - 1)).sqrt ha +
      (r.2.1 - x <<< (2 ^ (n + 1) - 1)).sqrt hb)).HasInv 1 := by
  have nz : 2 ^ (n + 1) - 1 ≠ 0 := by simp [Nat.sub_eq_zero_iff_le]
  obtain ⟨⟨m', am⟩, ⟨x', ax⟩, _, _⟩ := h
  obtain ⟨a1, b1⟩ := g.approx_sqrts am ax (ha := ha) (hb := hb)
  refine .intro (y' := fun z ↦ div2 (
    (descent k (n + 1) z (m' z) f - z ^ (2 ^ (n + 1) - 1) * m' z).sqrt +
    (descent k (n + 1) z (x' z) f - z ^ (2 ^ (n + 1) - 1) * x' z).sqrt))
    (approx_div2 (approx_add a1 b1)) ?_ ?_
  · simp only [descent_zero, zero_pow nz, zero_mul, sub_zero, Complex.sqrt_one, div2_eq_mul]
    norm_num
  · simp only [descent_zero, zero_pow nz, zero_mul, sub_zero, Complex.sqrt_one, div2_eq_mul]
    norm_num

/-- The recursive case of `descent_s` -/
lemma DescentSGood.step (g : DescentSGood k (n + 1) m x f r) (kn : ¬k < 2 ^ n)
    {ha : (r.1 - m <<< (2 ^ (n + 1) - 1)).Monic} {hb : (r.2.1 - x <<< (2 ^ (n + 1) - 1)).Monic}
    {hi : (div2 ((r.1 - m <<< (2 ^ (n + 1) - 1)).sqrt ha +
      (r.2.1 - x <<< (2 ^ (n + 1) - 1)).sqrt hb)).HasInv 1} :
    DescentSGood k n m x (f + 1) ((r.1 - m <<< (2 ^ (n + 1) - 1)).sqrt ha,
      (r.2.1 - x <<< (2 ^ (n + 1) - 1)).sqrt hb,
      div2 ((r.2.2 - (.const 1 x.order : Series α) <<< (2 ^ (n + 1) - 1)) *
        (div2 ((r.1 - m <<< (2 ^ (n + 1) - 1)).sqrt ha +
          (r.2.1 - x <<< (2 ^ (n + 1) - 1)).sqrt hb)).inv 1 hi)) := by
  have nz : 2 ^ (n + 1) - 1 ≠ 0 := by simp [Nat.sub_eq_zero_iff_le]
  refine ⟨fun mo ↦ ?_, fun {m' x'} am ax ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := g.orders mo
    simp [h1, h2, h3, mo]
  · obtain ⟨_, _, gd⟩ := g.approxs am ax
    obtain ⟨a1, b1⟩ := g.approx_sqrts am ax (ha := ha) (hb := hb)
    simp only [descent, descent_s, kn, ↓reduceIte]
    refine ⟨a1, b1, ?_⟩
    have e : ∀ u v w : ℂ, u / (v + w) = div2 (u * (div2 (v + w))⁻¹) := by
      intro u v w
      simp only [div2_eq_mul, mul_inv, inv_inv, div_eq_mul_inv]
      ring
    simp only [e]
    refine approx_div2 (approx_mul (approx_sub gd (by approx)) ?_)
    refine Series.approx_inv (approx_div2 (approx_add a1 b1)) ?_ ?_
    · simp only [descent_zero, zero_pow nz, zero_mul, sub_zero, Complex.sqrt_one, div2_eq_mul]
      norm_num
    · simp only [descent_zero, zero_pow nz, zero_mul, sub_zero, Complex.sqrt_one, div2_eq_mul]
      norm_num

/-- `Series` computation of `descent` at a point series `m` and at an enclosure `x`, and of
`descent_s` between them, with the proof that it is one -/
def Series.descent_s_aux (k n : ℕ) (m x : Series α) (f : ℕ) (h : DescentSOk k n m x f) :
    {r : Series α × Series α × Series α // DescentSGood k n m x f r} :=
  match f, h with
  | 0, h => ⟨(.const 1 x.order, .const 1 x.order, .const 0 x.order), .base h (.inl rfl)⟩
  | f + 1, h =>
    if kn : k < 2 ^ n then
      ⟨(.const 1 x.order, .const 1 x.order, .const 0 x.order), .base h (.inr kn)⟩ else
    let s := 2 ^ (n + 1) - 1
    let r := Series.descent_s_aux k (n + 1) m x f h.succ
    let a := sqrt (r.1.1 - m <<< s) (r.2.monic h.succ).1
    let b := sqrt (r.1.2.1 - x <<< s) (r.2.monic h.succ).2
    ⟨(a, b, div2 ((r.1.2.2 - (const 1 x.order : Series α) <<< s) *
      (div2 (a + b)).inv 1 (r.2.hasInv h.succ))), r.2.step kn⟩

/-- `Series` computation of `descent` at a point series `m` and at an enclosure `x`, and of
`descent_s` between them -/
def Series.descent_s (k n : ℕ) (m x : Series α) (f : ℕ) (h : DescentSOk k n m x f) :
    Series α × Series α × Series α :=
  (Series.descent_s_aux k n m x f h).1

variable {h : DescentSOk k n m x f}

lemma order_descent_s (mo : m.order = x.order) :
    (Series.descent_s k n m x f h).1.order = x.order ∧
    (Series.descent_s k n m x f h).2.1.order = x.order ∧
    (Series.descent_s k n m x f h).2.2.order = x.order :=
  (Series.descent_s_aux k n m x f h).2.orders mo

lemma approx_descent_s {m' x' : ℂ → ℂ} (am : approx m m')
    (ax : approx x x') :
    approx (Series.descent_s k n m x f h).1 (fun z ↦ descent k n z (m' z) f) ∧
    approx (Series.descent_s k n m x f h).2.1 (fun z ↦ descent k n z (x' z) f) ∧
    approx (Series.descent_s k n m x f h).2.2 (fun z ↦ descent_s k n z (m' z) (x' z) f) :=
  (Series.descent_s_aux k n m x f h).2.approxs am ax

end DescentS

/-!
### Newton's method for `pray` using `descent`
-/

omit [Div2 α] [Div2Zero α] [ApproxDiv2 α ℂ] in
lemma PrayGood.ok {p : Series α} (g : PrayGood k p) : DescentOk k 0 p k := by
  obtain ⟨ap, order⟩ := g
  exact ⟨ap, by omega, order⟩

lemma PrayGood.hasInv {p : Series α} (g : PrayGood k p) :
    (.const 1 k - (p.descent k 0 k g.ok).2 : Series α).HasInv 1 := by
  obtain ⟨⟨p', ap⟩, _⟩ := g
  exact hasInv_one_sub (approx_descent_p ap) (by simp)

lemma DescentSOk.hasInv {m x : Series α} (h : DescentSOk k 0 m x k) :
    (.const 1 k - (Series.descent_s k 0 m x k h).2.2 : Series α).HasInv 1 := by
  obtain ⟨⟨m', am⟩, ⟨x', ax⟩, _, _⟩ := h
  exact hasInv_one_sub (approx_descent_s am ax).2.2 (by simp)

/-- Newton solvers for `pray` using `descent` -/
def pray_newton (k : ℕ) : Newton α where
  order := k
  start := 1
  good := PrayGood k
  good2 m x := DescentSOk k 0 m x k
  step p g :=
    let r := p.descent k 0 k g.ok
    p - (p - r.1) * (.const 1 k - r.2).inv 1 g.hasInv
  tight m x g :=
    let r := Series.descent_s k 0 m x k g
    m - (m - r.1) * (.const 1 k - r.2.2).inv 1 g.hasInv
  order_step p g le := by simp [le]
  order_tight m x g mo le := by
    obtain ⟨h1, _, h3⟩ := order_descent_s (h := g) mo
    simp [h1, h3, mo, le]

/-- `pray_newton` is correct! -/
lemma valid_pray_newton (k : ℕ) :
    (pray_newton k : Newton α).Valid (fun z p : ℂ ↦ p - descent k 0 z p k) 0 1 where
  df := contDiffAt_snd.sub contDiffAt_descent
  dy := contDiffAt_const
  fc := by simp
  f0 := by simp
  start := by simp [pray_newton]
  good _ a _ le := ⟨⟨_, a⟩, le⟩
  good2 am _ ax _ _ _ le := ⟨⟨_, am⟩, ⟨_, ax⟩, by omega, le⟩
  step {p p'} g p'0 a po le := by
    simp only [pray_newton] at le
    refine approx_sub a (approx_mul ?_ ?_)
    · simp only [Pi.zero_apply, sub_zero]
      exact approx_sub a (approx_descent a)
    · have de : ∀ᶠ z in 𝓝 0, deriv (fun p ↦ p - descent k 0 z p k) (p' z) =
          1 - descent_p k 0 z (p' z) k := by
        have t : ContinuousAt (fun z ↦ (z, p' z)) 0 := by
          have pc := (a 0 (by omega)).1.continuousAt
          fun_prop
        simp only [ContinuousAt, p'0] at t
        filter_upwards [t.eventually (hasDerivAt_descent (k := k) (n := 0) (f := k))] with z d
        rw [deriv_fun_sub (by fun_prop) d.differentiableAt, deriv_id'', d.deriv]
      refine Series.approx_inv ?_ (by simp) (by simp)
      refine Series.congr_right_of_eventuallyEq ?_ de
      exact approx_sub Series.approx_one (approx_descent_p a)
  tight {m x m' x'} g am m0 ax x0 mo xo xle fx := by
    simp only [pray_newton] at xle
    obtain ⟨ha, _, hd⟩ := approx_descent_s (h := g) am ax
    have dm : ContDiffAt ℂ (x.order - 1) m' 0 := mo ▸ Series.contDiffAt_of_approx am (mo ▸ xo)
    have dx : ContDiffAt ℂ (x.order - 1) x' 0 := Series.contDiffAt_of_approx ax xo
    refine Newton.approx_of_newton_tight (k := x.order) (f := fun z p : ℂ ↦ p - descent k 0 z p k)
      (y := 0) ?_ ?_ (m0.trans x0.symm) dm dx contDiffAt_const fx ?_ ?_
    · rw [x0]
      exact contDiffAt_snd.sub contDiffAt_descent
    · simp [x0]
    · have e : newton_tight_fun (fun z p ↦ p - descent k 0 z p k) 0 m' x' =ᶠ[𝓝 0] fun z ↦
          m' z - (m' z - descent k 0 z (m' z) k) * (1 - descent_s k 0 z (m' z) (x' z) k)⁻¹ := by
        have mc := dm.continuousAt
        have xc := dx.continuousAt
        have t : ContinuousAt (fun z ↦ (z, m' z, x' z)) 0 := by fun_prop
        have ta : ContinuousAt (fun z ↦ (z, m' z)) 0 := by fun_prop
        simp only [ContinuousAt, m0, x0] at t ta
        filter_upwards [t.eventually (dslope_descent (k := k) (n := 0) (f := k)),
          ta.eventually (hasDerivAt_descent (k := k) (n := 0) (f := k))] with z ds da
        simp only [newton_tight_fun, Pi.zero_apply, sub_zero, div_eq_mul_inv]
        rw [dslope_fun_sub differentiableAt_fun_id da.differentiableAt, dslope_id', ds]
      refine Series.congr_right_of_eventuallyEq ?_ e
      simp only [pray_newton]
      refine approx_sub am (approx_mul (approx_sub am ha) ?_)
      exact Series.approx_inv (approx_sub Series.approx_one hd) (by simp) (by simp)
    · obtain ⟨h1, _, h3⟩ := order_descent_s (h := g) mo
      simp [pray_newton, h1, h3, mo, xle]

/-- Series computation of `pray` -/
def spray (k : ℕ) : Series α :=
  (pray_newton k).solve (valid_pray_newton k).isValid k (Nat.le_refl k)

/-- `spray` approximates the Mandelbrot Böttcher series -/
@[approx] lemma approx_spray (k : ℕ) : approx (spray k : Series α) (pray 2) := by
  apply (valid_pray_newton k).approx_exact
  · simp only [pray_zero]
  · intro i lt
    exact (pray_analytic (by simp)).of_le le_top
  · refine SeriesEq.congr_left (f := 0) (SeriesEq.refl ?_) ?_
    · intro i lt
      exact contDiffAt_const
    · filter_upwards [descent_eq_pray (k := k)] with z e
      aesop

@[simp] lemma order_spray (k : ℕ) : (spray k : Series α).order = k :=
  Newton.order_solve
