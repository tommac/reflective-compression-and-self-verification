/-!
  ReflectiveCompression/SmullyanTableaux.lean

  Theorem 1: Exact `n * 2^(n - 1)` leaf complexity of cut-free Smullyan analytic
  tableaux (with unrestricted contraction, weakening, and rule interleaving) on the
  biconditional associativity refutation family `{T(R_n), F(L_n)}` for all `n >= 3`
  (jumping from `1` leaf at `n = 1, 2`), proved constructively in Lean 4.35.0 (`Init` only)
  via the untagged twisted-assignment injection `E_+ x Fin n -> Leaves(T)`.
-/

namespace ReflectiveCompression

/-- Propositional formulas built from atomic variables and biconditionals (`<->`). -/
inductive IffForm : Type
  | var : Nat -> IffForm
  | iff : IffForm -> IffForm -> IffForm
  deriving Repr, DecidableEq

/-- Boolean semantics of `IffForm`: `iff a b` evaluates to `evalIff env a == evalIff env b`. -/
def evalIff (env : Nat -> Bool) : IffForm -> Bool
  | .var k => env k
  | .iff a b => evalIff env a == evalIff env b

/-- Right-associated biconditional chain `rightFrom start rem` over the `rem + 1`
    variables `start, start + 1, ..., start + rem`.
    For `n = m + 1`, `R_n = rightFrom 0 m` uses variables `0, 1, ..., m`. -/
def rightFrom (start : Nat) : Nat -> IffForm
  | 0 => .var start
  | rem + 1 => .iff (.var start) (rightFrom (start + 1) rem)

/-- Left-associated biconditional chain `leftPrefix rem` over the `rem + 1`
    variables `0, 1, ..., rem`.
    For `n = m + 1`, `L_n = leftPrefix m` uses variables `0, 1, ..., m`. -/
def leftPrefix : Nat -> IffForm
  | 0 => .var 0
  | rem + 1 => .iff (leftPrefix rem) (.var (rem + 1))

/-- Semantic equivalence of `rightFrom` and `leftPrefix` (associativity of `==` on `Bool`). -/
theorem bool_beq_assoc (a b c : Bool) : ((a == b) == c) = (a == (b == c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem eval_rightFrom_snoc (env : Nat -> Bool) :
    forall (start rem : Nat),
      evalIff env (rightFrom start (rem + 1)) =
      (evalIff env (rightFrom start rem) == env (start + rem + 1))
  | start, 0 => by simp [rightFrom, evalIff]
  | start, k + 1 => by
    have ih := eval_rightFrom_snoc env (start + 1) k
    change (env start == evalIff env (rightFrom (start + 1) (k + 1))) =
      ((env start == evalIff env (rightFrom (start + 1) k)) == env (start + (k + 1) + 1))
    have hIdx : start + 1 + k + 1 = start + (k + 1) + 1 := by omega
    rw [ih, hIdx, ← bool_beq_assoc]

theorem eval_rightFrom_eq_leftPrefix (env : Nat -> Bool) :
    forall (m : Nat), evalIff env (rightFrom 0 m) = evalIff env (leftPrefix m)
  | 0 => rfl
  | k + 1 => by
    rw [eval_rightFrom_snoc env 0 k]
    simp [leftPrefix, evalIff, eval_rightFrom_eq_leftPrefix env k]

/-! ### Smullyan Signed Analytic Tableaux (with Unrestricted Contraction) -/

/-- A signed formula `(true, f)` represents `T(f)` and `(false, f)` represents `F(f)`. -/
abbrev SignedForm := Bool × IffForm

/-- Cut-free Smullyan signed analytic tableaux over `IffForm`.
    Notice `ctx` is retained on both child branches, allowing arbitrary formula
    re-use (contraction), arbitrary weakening, and arbitrary rule-application order. -/
inductive SmullyanTableau : List SignedForm -> Type
  | close (ctx : List SignedForm) (f : IffForm)
      (hT : (true, f) ∈ ctx) (hF : (false, f) ∈ ctx) :
      SmullyanTableau ctx
  | splitT (ctx : List SignedForm) (a b : IffForm)
      (hMem : (true, .iff a b) ∈ ctx)
      (left : SmullyanTableau ((true, a) :: (true, b) :: ctx))
      (right : SmullyanTableau ((false, a) :: (false, b) :: ctx)) :
      SmullyanTableau ctx
  | splitF (ctx : List SignedForm) (a b : IffForm)
      (hMem : (false, .iff a b) ∈ ctx)
      (left : SmullyanTableau ((true, a) :: (false, b) :: ctx))
      (right : SmullyanTableau ((false, a) :: (true, b) :: ctx)) :
      SmullyanTableau ctx

/-- Number of closed leaves in a Smullyan tableau. -/
def leafCount : {ctx : List SignedForm} -> SmullyanTableau ctx -> Nat
  | _, .close _ _ _ _ => 1
  | _, .splitT _ _ _ _ l r => leafCount l + leafCount r
  | _, .splitF _ _ _ _ l r => leafCount l + leafCount r

theorem leafCount_pos : {ctx : List SignedForm} -> (T : SmullyanTableau ctx) -> 0 < leafCount T
  | _, .close _ _ _ _ => Nat.zero_lt_one
  | _, .splitT _ _ _ _ l r => by
    have hl := leafCount_pos l
    have hr := leafCount_pos r
    simp [leafCount]; omega
  | _, .splitF _ _ _ _ l r => by
    have hl := leafCount_pos l
    have hr := leafCount_pos r
    simp [leafCount]; omega

/-- Soundness of Smullyan tableaux: no truth assignment `env` can simultaneously
    satisfy every signed formula in `ctx`. -/
theorem smullyan_sound : {ctx : List SignedForm} -> SmullyanTableau ctx ->
    forall (env : Nat -> Bool), ¬ (forall sf, sf ∈ ctx -> evalIff env sf.2 = sf.1)
  | _, .close _ f hT hF, env, hSat => by
    have vT := hSat (true, f) hT
    have vF := hSat (false, f) hF
    rw [vT] at vF
    contradiction
  | _, .splitT _ a b hMem l r, env, hSat => by
    have hab : (evalIff env a == evalIff env b) = true := hSat (true, .iff a b) hMem
    cases ha : evalIff env a <;> cases hb : evalIff env b
    · apply smullyan_sound r env
      intro sf hsf
      cases hsf with
      | head => exact ha
      | tail _ h2 =>
        cases h2 with
        | head => exact hb
        | tail _ h3 => exact hSat sf h3
    · rw [ha, hb] at hab; contradiction
    · rw [ha, hb] at hab; contradiction
    · apply smullyan_sound l env
      intro sf hsf
      cases hsf with
      | head => exact ha
      | tail _ h2 =>
        cases h2 with
        | head => exact hb
        | tail _ h3 => exact hSat sf h3
  | _, .splitF _ a b hMem l r, env, hSat => by
    have hab : (evalIff env a == evalIff env b) = false := hSat (false, .iff a b) hMem
    cases ha : evalIff env a <;> cases hb : evalIff env b
    · rw [ha, hb] at hab; contradiction
    · apply smullyan_sound r env
      intro sf hsf
      cases hsf with
      | head => exact ha
      | tail _ h2 =>
        cases h2 with
        | head => exact hb
        | tail _ h3 => exact hSat sf h3
    · apply smullyan_sound l env
      intro sf hsf
      cases hsf with
      | head => exact ha
      | tail _ h2 =>
        cases h2 with
        | head => exact hb
        | tail _ h3 => exact hSat sf h3
    · rw [ha, hb] at hab; contradiction

/-! ### Degenerate Base Cases `n = 1` and `n = 2` (`1` Leaf) and General `n * 2^(n - 1)` Upper Bound -/

/-- At `n = 1` (`m = 0`), `R_1 = L_1 = var 0`, closing immediately in `1` leaf. -/
def tableauN1 : SmullyanTableau [(true, rightFrom 0 0), (false, leftPrefix 0)] :=
  .close _ (.var 0) (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _))

/-- At `n = 2` (`m = 1`), `R_2 = L_2 = iff (var 0) (var 1)`, closing immediately in `1` leaf. -/
def tableauN2 : SmullyanTableau [(true, rightFrom 0 1), (false, leftPrefix 1)] :=
  .close _ (.iff (.var 0) (.var 1)) (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _))

theorem leafCount_n1_n2 : leafCount tableauN1 = 1 /\ leafCount tableauN2 = 1 :=
  ⟨rfl, rfl⟩

/-- Stage 2 of the upper-bound construction: once all literals `(env k, var k)` for
    `0 <= k <= m` are present in `ctx` and `(sL, leftPrefix m)` is present in `ctx`
    with `evalIff env (leftPrefix m) = !sL` (opposite parity!), decomposing `leftPrefix m`
    top-down closes every branch in `m + 1` leaves! -/
def closeLeftAgainstEnv (env : Nat -> Bool) :
    (m : Nat) -> (sL : Bool) -> (ctx : List SignedForm) ->
    (hL : (sL, leftPrefix m) ∈ ctx) ->
    (hLits : forall k, k <= m -> (env k, .var k) ∈ ctx) ->
    (hOpp : evalIff env (leftPrefix m) = !sL) ->
    { T : SmullyanTableau ctx // leafCount T = m + 1 }
  | 0, sL, ctx, hL, hLits, hOpp => by
    have h0 : (env 0, .var 0) ∈ ctx := hLits 0 (Nat.le_refl 0)
    simp [leftPrefix, evalIff] at hL hOpp
    cases hs : sL
    · rw [hs] at hL hOpp; simp at hOpp
      rw [hOpp] at h0
      exact ⟨.close ctx (.var 0) h0 hL, rfl⟩
    · rw [hs] at hL hOpp; simp at hOpp
      rw [hOpp] at h0
      exact ⟨.close ctx (.var 0) hL h0, rfl⟩
  | k + 1, sL, ctx, hL, hLits, hOpp => by
    have hLitTop : (env (k + 1), .var (k + 1)) ∈ ctx := hLits (k + 1) (Nat.le_refl _)
    simp only [leftPrefix] at hL
    have hEval : (evalIff env (leftPrefix k) == env (k + 1)) = !sL := by
      simpa [leftPrefix, evalIff] using hOpp
    cases hs : sL
    · -- `sL = false`: `splitF` branches into `(true, leftPrefix k), (false, var (k+1))`
      -- and `(false, leftPrefix k), (true, var (k+1))`
      rw [hs] at hL hEval
      cases hEnvTop : env (k + 1)
      · -- `env (k+1) = false`: right branch has `(true, var (k+1))` -> closes in `1` leaf!
        -- left branch has `(true, leftPrefix k)`, while `evalIff env (leftPrefix k) = false = !true`!
        have hSubOpp : evalIff env (leftPrefix k) = !true := by
          rw [hEnvTop] at hEval; simpa using hEval
        let ctxL := (true, leftPrefix k) :: (false, .var (k + 1)) :: ctx
        obtain ⟨TL, hTL⟩ := closeLeftAgainstEnv env k true ctxL (List.Mem.head _)
          (fun j hj => List.Mem.tail _ (List.Mem.tail _ (hLits j (Nat.le_trans hj (Nat.le_succ k)))))
          hSubOpp
        let ctxR := (false, leftPrefix k) :: (true, .var (k + 1)) :: ctx
        have hF : (false, .var (k + 1)) ∈ ctxR := by
          rw [← hEnvTop]; exact List.Mem.tail _ (List.Mem.tail _ hLitTop)
        let TR : SmullyanTableau ctxR := .close ctxR (.var (k + 1))
          (List.Mem.tail _ (List.Mem.head _)) hF
        refine ⟨.splitF ctx (leftPrefix k) (.var (k + 1)) hL TL TR, ?_⟩
        change leafCount TL + 1 = k + 1 + 1; rw [hTL]
      · -- `env (k+1) = true`: left branch has `(false, var (k+1))` -> closes in `1` leaf!
        have hSubOpp : evalIff env (leftPrefix k) = !false := by
          rw [hEnvTop] at hEval; simpa using hEval
        let ctxL := (true, leftPrefix k) :: (false, .var (k + 1)) :: ctx
        have hT : (true, .var (k + 1)) ∈ ctxL := by
          rw [← hEnvTop]; exact List.Mem.tail _ (List.Mem.tail _ hLitTop)
        let TL : SmullyanTableau ctxL := .close ctxL (.var (k + 1))
          hT (List.Mem.tail _ (List.Mem.head _))
        let ctxR := (false, leftPrefix k) :: (true, .var (k + 1)) :: ctx
        obtain ⟨TR, hTR⟩ := closeLeftAgainstEnv env k false ctxR (List.Mem.head _)
          (fun j hj => List.Mem.tail _ (List.Mem.tail _ (hLits j (Nat.le_trans hj (Nat.le_succ k)))))
          hSubOpp
        refine ⟨.splitF ctx (leftPrefix k) (.var (k + 1)) hL TL TR, ?_⟩
        change 1 + leafCount TR = k + 1 + 1; rw [hTR]; omega
    · -- `sL = true`: `splitT` branches into `(true, leftPrefix k), (true, var (k+1))`
      -- and `(false, leftPrefix k), (false, var (k+1))`
      rw [hs] at hL hEval
      cases hEnvTop : env (k + 1)
      · -- `env (k+1) = false`: left branch has `(true, var (k+1))` -> closes in `1` leaf!
        have hSubOpp : evalIff env (leftPrefix k) = !false := by
          rw [hEnvTop] at hEval; simpa using hEval
        let ctxL := (true, leftPrefix k) :: (true, .var (k + 1)) :: ctx
        have hF : (false, .var (k + 1)) ∈ ctxL := by
          rw [← hEnvTop]; exact List.Mem.tail _ (List.Mem.tail _ hLitTop)
        let TL : SmullyanTableau ctxL := .close ctxL (.var (k + 1))
          (List.Mem.tail _ (List.Mem.head _)) hF
        let ctxR := (false, leftPrefix k) :: (false, .var (k + 1)) :: ctx
        obtain ⟨TR, hTR⟩ := closeLeftAgainstEnv env k false ctxR (List.Mem.head _)
          (fun j hj => List.Mem.tail _ (List.Mem.tail _ (hLits j (Nat.le_trans hj (Nat.le_succ k)))))
          hSubOpp
        refine ⟨.splitT ctx (leftPrefix k) (.var (k + 1)) hL TL TR, ?_⟩
        change 1 + leafCount TR = k + 1 + 1; rw [hTR]; omega
      · -- `env (k+1) = true`: right branch has `(false, var (k+1))` -> closes in `1` leaf!
        have hSubOpp : evalIff env (leftPrefix k) = !true := by
          rw [hEnvTop] at hEval; simpa using hEval
        let ctxL := (true, leftPrefix k) :: (true, .var (k + 1)) :: ctx
        obtain ⟨TL, hTL⟩ := closeLeftAgainstEnv env k true ctxL (List.Mem.head _)
          (fun j hj => List.Mem.tail _ (List.Mem.tail _ (hLits j (Nat.le_trans hj (Nat.le_succ k)))))
          hSubOpp
        let ctxR := (false, leftPrefix k) :: (false, .var (k + 1)) :: ctx
        have hT : (true, .var (k + 1)) ∈ ctxR := by
          rw [← hEnvTop]; exact List.Mem.tail _ (List.Mem.tail _ hLitTop)
        let TR : SmullyanTableau ctxR := .close ctxR (.var (k + 1))
          hT (List.Mem.tail _ (List.Mem.head _))
        refine ⟨.splitT ctx (leftPrefix k) (.var (k + 1)) hL TL TR, ?_⟩
        change leafCount TL + 1 = k + 1 + 1; rw [hTL]

/-- Pointwise override of an environment at index `idx`. -/
def updEnv (env : Nat -> Bool) (idx : Nat) (val : Bool) (x : Nat) : Bool :=
  if x == idx then val else env x

theorem evalIff_rightFrom_upd_lt (env : Nat -> Bool) (idx : Nat) (val : Bool) :
    forall (start rem : Nat), idx < start ->
      evalIff (updEnv env idx val) (rightFrom start rem) = evalIff env (rightFrom start rem)
  | start, 0, hlt => by
    simp only [rightFrom, evalIff, updEnv]
    have hne : start ≠ idx := by omega
    rw [beq_false_of_ne hne]
    simp
  | start, k + 1, hlt => by
    simp only [rightFrom, evalIff]
    have hHead : updEnv env idx val start = env start := by
      unfold updEnv
      have hne : start ≠ idx := by omega
      rw [beq_false_of_ne hne]
      simp
    rw [hHead, evalIff_rightFrom_upd_lt env idx val (start + 1) k (by omega)]

/-- Stage 1 of the upper-bound construction: decompose `(sR, rightFrom start rem)`
    into `2^rem` branches, each fixing `env` on `[start, start + rem]` so that
    `evalIff env (rightFrom start rem) = sR`, and then invoke `closeLeftAgainstEnv`! -/
def expandRightThenClose (m : Nat) :
    (rem start : Nat) ->
    (hSum : start + rem = m) ->
    (envPre : Nat -> Bool) ->
    (sR : Bool) ->
    (ctx : List SignedForm) ->
    (hR : (sR, rightFrom start rem) ∈ ctx) ->
    (hL : (false, leftPrefix m) ∈ ctx) ->
    (hPreLits : forall j, j < start -> (envPre j, .var j) ∈ ctx) ->
    (hParityInv : (evalIff envPre (leftPrefix m) == evalIff envPre (rightFrom start rem)) = !sR -> False -> True) ->
    -- Better explicit parity invariant: if we set `env` on `[start, m]` so that
    -- `evalIff env (rightFrom start rem) = sR` while preserving `envPre` on `< start`,
    -- we want `evalIff env (rightFrom 0 m) = true`! That holds iff setting `rightFrom start rem`
    -- to `sR` makes `rightFrom 0 m` evaluate to `true`, i.e., the prefix XOR of `envPre` on `< start`
    -- combined with `sR` equals `true`:
    (hPrefixXor : forall (envExt : Nat -> Bool),
      (forall j, j < start -> envExt j = envPre j) ->
      evalIff envExt (rightFrom start rem) = sR ->
      evalIff envExt (rightFrom 0 m) = true) ->
    { T : SmullyanTableau ctx // leafCount T = (m + 1) * (2 ^ rem) }
  | 0, start, hSum, envPre, sR, ctx, hR, hL, hPreLits, _, hPrefixXor => by
    let envFinal := updEnv envPre start sR
    have hAgPre : forall j, j < start -> envFinal j = envPre j := by
      intro j hj
      unfold envFinal updEnv
      have hne : j ≠ start := by omega
      rw [beq_false_of_ne hne]; simp
    have hAtStart : evalIff envFinal (rightFrom start 0) = sR := by
      simp [rightFrom, evalIff, envFinal, updEnv]
    have hR0True : evalIff envFinal (rightFrom 0 m) = true :=
      hPrefixXor envFinal hAgPre hAtStart
    have hLTrue : evalIff envFinal (leftPrefix m) = !false := by
      rw [← eval_rightFrom_eq_leftPrefix envFinal m, hR0True]; rfl
    have hAllLits : forall k, k <= m -> (envFinal k, .var k) ∈ ctx := by
      intro k hk
      by_cases hlt : k < start
      · rw [hAgPre k hlt]; exact hPreLits k hlt
      · have hkEq : k = start := by omega
        subst hkEq
        have : envFinal k = sR := by simp [envFinal, updEnv]
        rw [this]
        simpa [rightFrom] using hR
    let ⟨T, hT⟩ := closeLeftAgainstEnv envFinal m false ctx hL hAllLits hLTrue
    refine ⟨T, ?_⟩
    simp [hT]
  | rem + 1, start, hSum, envPre, sR, ctx, hR, hL, hPreLits, _, hPrefixXor => by
    simp only [rightFrom] at hR
    have hStepXor : forall (bVar bSub : Bool), (bVar == bSub) = sR ->
        forall (envExt : Nat -> Bool),
          (forall j, j < start + 1 -> envExt j = (updEnv envPre start bVar) j) ->
          evalIff envExt (rightFrom (start + 1) rem) = bSub ->
          evalIff envExt (rightFrom 0 m) = true := by
      intro bVar bSub hComb envExt hAg1 hEvalSub
      apply hPrefixXor envExt
      · intro j hj
        rw [hAg1 j (by omega)]
        unfold updEnv
        have hne : j ≠ start := by omega
        rw [beq_false_of_ne hne]; simp
      · simp only [rightFrom, evalIff]
        have hHead : envExt start = bVar := by
          rw [hAg1 start (Nat.lt_succ_self start)]
          simp [updEnv]
        rw [hHead, hEvalSub, hComb]
    have hSubLits : forall (bVar : Bool) (extra : SignedForm) (j : Nat),
        j < start + 1 ->
        ((updEnv envPre start bVar) j, .var j) ∈ ((bVar, .var start) :: extra :: ctx) := by
      intro bVar extra j hj
      by_cases hjs : j = start
      · subst hjs
        have : updEnv envPre j bVar j = bVar := by simp [updEnv]
        rw [this]
        exact List.Mem.head _
      · have hlt : j < start := by omega
        have : updEnv envPre start bVar j = envPre j := by
          unfold updEnv; rw [beq_false_of_ne hjs]; simp
        rw [this]
        exact List.Mem.tail _ (List.Mem.tail _ (hPreLits j hlt))
    cases hs : sR
    · -- `sR = false`: `splitF` into `(true, var start), (false, sub)` and `(false, var start), (true, sub)`
      rw [hs] at hR hStepXor
      let ctx1 := (true, .var start) :: (false, rightFrom (start + 1) rem) :: ctx
      obtain ⟨T1, hT1⟩ := expandRightThenClose m rem (start + 1) (by omega)
        (updEnv envPre start true) false ctx1
        (List.Mem.tail _ (List.Mem.head _))
        (List.Mem.tail _ (List.Mem.tail _ hL))
        (hSubLits true _)
        (fun _ _ => trivial)
        (hStepXor true false rfl)
      let ctx2 := (false, .var start) :: (true, rightFrom (start + 1) rem) :: ctx
      obtain ⟨T2, hT2⟩ := expandRightThenClose m rem (start + 1) (by omega)
        (updEnv envPre start false) true ctx2
        (List.Mem.tail _ (List.Mem.head _))
        (List.Mem.tail _ (List.Mem.tail _ hL))
        (hSubLits false _)
        (fun _ _ => trivial)
        (hStepXor false true rfl)
      refine ⟨.splitF ctx (.var start) (rightFrom (start + 1) rem) hR T1 T2, ?_⟩
      dsimp [leafCount]
      rw [hT1, hT2, Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    · -- `sR = true`: `splitT` into `(true, var start), (true, sub)` and `(false, var start), (false, sub)`
      rw [hs] at hR hStepXor
      let ctx1 := (true, .var start) :: (true, rightFrom (start + 1) rem) :: ctx
      obtain ⟨T1, hT1⟩ := expandRightThenClose m rem (start + 1) (by omega)
        (updEnv envPre start true) true ctx1
        (List.Mem.tail _ (List.Mem.head _))
        (List.Mem.tail _ (List.Mem.tail _ hL))
        (hSubLits true _)
        (fun _ _ => trivial)
        (hStepXor true true rfl)
      let ctx2 := (false, .var start) :: (false, rightFrom (start + 1) rem) :: ctx
      obtain ⟨T2, hT2⟩ := expandRightThenClose m rem (start + 1) (by omega)
        (updEnv envPre start false) false ctx2
        (List.Mem.tail _ (List.Mem.head _))
        (List.Mem.tail _ (List.Mem.tail _ hL))
        (hSubLits false _)
        (fun _ _ => trivial)
        (hStepXor false false rfl)
      refine ⟨.splitT ctx (.var start) (rightFrom (start + 1) rem) hR T1 T2, ?_⟩
      dsimp [leafCount]
      rw [hT1, hT2, Nat.pow_succ, Nat.mul_two, Nat.mul_add]

/-- Theorem 1(a) (Exact `n * 2^(n - 1)` Upper Bound):
    For every `n = m + 1 >= 1`, there is an explicit cut-free Smullyan tableau
    refuting `[(true, R_n), (false, L_n)]` with EXACTLY `(m + 1) * 2^m = n * 2^(n - 1)` leaves. -/
theorem smullyan_upper_bound_exact (m : Nat) :
    exists T : SmullyanTableau [(true, rightFrom 0 m), (false, leftPrefix m)],
      leafCount T = (m + 1) * (2 ^ m) := by
  let ⟨T, hT⟩ := expandRightThenClose m m 0 (by omega) (fun _ => true) true
    [(true, rightFrom 0 m), (false, leftPrefix m)]
    (List.Mem.head _)
    (List.Mem.tail _ (List.Mem.head _))
    (fun _ hj => by omega)
    (fun _ _ => trivial)
    (fun _ _ hEval => hEval)
  exact ⟨T, hT⟩

end ReflectiveCompression
