import ReflectiveCompression.SmullyanTableaux

/-!
  ReflectiveCompression/SmullyanLowerBound.lean

  Theorem 1(b): Exact `(r + 3) * 2^(r + 2) = n * 2^(n - 1)` lower bound on the leaf
  count of EVERY cut-free Smullyan analytic tableau (allowing arbitrary rule
  interleaving, contraction, and weakening) refuting `[(true, R_n), (false, L_n)]`
  for all `n = r + 3 >= 3`, proved constructively via untagged leaf-context decoding.
-/

namespace ReflectiveCompression

/-! ### Subformula Classification and Disjointness for `n >= 3` -/

/-- Structural characterization of `R_n`-subformulas (`n = m + 1`, `R_n = rightFrom 0 m`). -/
def IsRSub (n : Nat) (f : IffForm) : Prop :=
  (exists k, k < n /\ f = .var k) \/
  (exists i rem, 1 <= rem /\ i + rem + 1 = n /\ f = rightFrom i rem)

/-- Structural characterization of `L_n`-subformulas (`n = m + 1`, `L_n = leftPrefix m`). -/
def IsLSub (n : Nat) (f : IffForm) : Prop :=
  (exists k, k < n /\ f = .var k) \/
  (exists j, 1 <= j /\ j < n /\ f = leftPrefix j)

/-- Compound Disjointness Lemma (`n >= 3`): no compound formula `.iff a b` is
    simultaneously an `R_n`-subformula and an `L_n`-subformula! -/
theorem not_both_rsub_lsub_compound {n : Nat} (hn : 3 <= n) (a b : IffForm)
    (hR : IsRSub n (.iff a b)) (hL : IsLSub n (.iff a b)) : False := by
  rcases hR with ⟨k, _, hVar⟩ | ⟨i, rem, hRemPos, hSum, hEqR⟩
  · cases hVar
  · rcases hL with ⟨k, _, hVar⟩ | ⟨j, hjPos, hjLt, hEqL⟩
    · cases hVar
    · cases rem with
      | zero => omega
      | succ rem' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [rightFrom] at hEqR
          simp only [leftPrefix] at hEqL
          injection hEqR with haR hbR
          injection hEqL with haL hbL
          -- From `haR : a = .var i` and `haL : a = leftPrefix j'`, `j'` must be `0` and `i = 0`!
          have hLeft : leftPrefix j' = .var i := haL.symm.trans haR
          cases j' with
          | succ j'' =>
            simp [leftPrefix] at hLeft
          | zero =>
            simp [leftPrefix] at hLeft
            subst hLeft
            -- Now `i = 0`, so `rem' + 2 = n >= 3`, hence `rem' >= 1`!
            -- Meanwhile `hbR : b = rightFrom 1 rem'` and `hbL : b = .var 1`!
            have hRight : rightFrom 1 rem' = .var 1 := hbR.symm.trans hbL
            cases rem' with
            | zero => omega
            | succ r2 =>
              simp [rightFrom] at hRight

/-! ### Ghost Branch Invariant and Untagged Leaf Routing -/

/-- Collect the multiset (list) of contexts at all closed leaves of `T`. -/
def leafContexts : {ctx : List SignedForm} -> SmullyanTableau ctx -> List (List SignedForm)
  | _, .close ctx _ _ _ => [ctx]
  | _, .splitT _ _ _ _ l r => leafContexts l ++ leafContexts r
  | _, .splitF _ _ _ _ l r => leafContexts l ++ leafContexts r

theorem leafContexts_length : {ctx : List SignedForm} -> (T : SmullyanTableau ctx) ->
    (leafContexts T).length = leafCount T
  | _, .close _ _ _ _ => rfl
  | _, .splitT _ _ _ _ l r => by
    simp [leafContexts, leafCount, leafContexts_length l, leafContexts_length r]
  | _, .splitF _ _ _ _ l r => by
    simp [leafContexts, leafCount, leafContexts_length l, leafContexts_length r]

/-- Invariant on an `R_n`-derived signed formula `(s, f)`:
    - `IsRSub n f` and `evalIff sigmaR f = s`;
    - prefix literal coverage in `ctx`: if `f = .var k`, all `j <= k` have `(sigmaR j, .var j) ∈ ctx`;
      if `f = rightFrom i rem` (`rem >= 1`), all `j < i` have `(sigmaR j, .var j) ∈ ctx`. -/
def RFormulaInv (n : Nat) (sigmaR : Nat -> Bool) (ctx : List SignedForm) (sf : SignedForm) : Prop :=
  evalIff sigmaR sf.2 = sf.1 /\
  ((exists k, k < n /\ sf.2 = .var k /\ forall j, j <= k -> (sigmaR j, .var j) ∈ ctx) \/
   (exists i rem, 1 <= rem /\ i + rem + 1 = n /\ sf.2 = rightFrom i rem /\
     forall j, j < i -> (sigmaR j, .var j) ∈ ctx))

/-- Invariant on an `L_n`-derived signed formula `(s, f)`:
    - `IsLSub n f` and `evalIff sigmaL f = s`;
    - suffix literal coverage in `ctx`: if `f = .var k`, all `k <= j < n` have `(sigmaL j, .var j) ∈ ctx`;
      if `f = leftPrefix i` (`1 <= i < n`), all `i < j < n` have `(sigmaL j, .var j) ∈ ctx`. -/
def LFormulaInv (n : Nat) (sigmaL : Nat -> Bool) (ctx : List SignedForm) (sf : SignedForm) : Prop :=
  evalIff sigmaL sf.2 = sf.1 /\
  ((exists k, k < n /\ sf.2 = .var k /\ forall j, k <= j -> j < n -> (sigmaL j, .var j) ∈ ctx) \/
   (exists i, 1 <= i /\ i < n /\ sf.2 = leftPrefix i /\
     forall j, i < j -> j < n -> (sigmaL j, .var j) ∈ ctx))

theorem rFormulaInv_to_isRSub {n : Nat} {sigmaR : Nat -> Bool} {ctx : List SignedForm} {sf : SignedForm}
    (h : RFormulaInv n sigmaR ctx sf) : IsRSub n sf.2 := by
  rcases h.2 with ⟨k, hk, hEq, _⟩ | ⟨i, rem, h1, h2, hEq, _⟩
  · left; exact ⟨k, hk, hEq⟩
  · right; exact ⟨i, rem, h1, h2, hEq⟩

theorem lFormulaInv_to_isLSub {n : Nat} {sigmaL : Nat -> Bool} {ctx : List SignedForm} {sf : SignedForm}
    (h : LFormulaInv n sigmaL ctx sf) : IsLSub n sf.2 := by
  rcases h.2 with ⟨k, hk, hEq, _⟩ | ⟨i, h1, h2, hEq, _⟩
  · left; exact ⟨k, hk, hEq⟩
  · right; exact ⟨i, h1, h2, hEq⟩

theorem rFormulaInv_weaken {n : Nat} {sigmaR : Nat -> Bool} {ctx ctx' : List SignedForm}
    (hSub : forall x, x ∈ ctx -> x ∈ ctx') {sf : SignedForm}
    (h : RFormulaInv n sigmaR ctx sf) : RFormulaInv n sigmaR ctx' sf := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨k, hk, hEq, hCov⟩ | ⟨i, rem, h1, h2, hEq, hCov⟩
  · left; exact ⟨k, hk, hEq, fun j hj => hSub _ (hCov j hj)⟩
  · right; exact ⟨i, rem, h1, h2, hEq, fun j hj => hSub _ (hCov j hj)⟩

theorem lFormulaInv_weaken {n : Nat} {sigmaL : Nat -> Bool} {ctx ctx' : List SignedForm}
    (hSub : forall x, x ∈ ctx -> x ∈ ctx') {sf : SignedForm}
    (h : LFormulaInv n sigmaL ctx sf) : LFormulaInv n sigmaL ctx' sf := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨k, hk, hEq, hCov⟩ | ⟨i, h1, h2, hEq, hCov⟩
  · left; exact ⟨k, hk, hEq, fun j hj1 hj2 => hSub _ (hCov j hj1 hj2)⟩
  · right; exact ⟨i, h1, h2, hEq, fun j hj1 hj2 => hSub _ (hCov j hj1 hj2)⟩

/-- Combined branch invariant: every signed formula in `ctx` satisfies either
    `RFormulaInv` or `LFormulaInv`. -/
def BranchInv (n : Nat) (sigmaR sigmaL : Nat -> Bool) (ctx : List SignedForm) : Prop :=
  forall sf, sf ∈ ctx -> RFormulaInv n sigmaR ctx sf \/ LFormulaInv n sigmaL ctx sf

/-- Decomposing an `RFormulaInv` compound formula `(s, .iff a b)` under signs
    `(sA, sB)` matching `(evalIff sigmaR a, evalIff sigmaR b)` preserves `RFormulaInv`
    on both `(sA, a)` and `(sB, b)` in `ctx' = (sA, a) :: (sB, b) :: ctx`! -/
theorem step_rFormulaInv {n : Nat} {sigmaR : Nat -> Bool} {ctx : List SignedForm}
    {s : Bool} {a b : IffForm}
    (hInv : RFormulaInv n sigmaR ctx (s, .iff a b))
    (sA sB : Bool) (hsA : evalIff sigmaR a = sA) (hsB : evalIff sigmaR b = sB) :
    let ctx' := (sA, a) :: (sB, b) :: ctx
    RFormulaInv n sigmaR ctx' (sA, a) /\ RFormulaInv n sigmaR ctx' (sB, b) := by
  intro ctx'
  rcases hInv.2 with ⟨k, _, hVar, _⟩ | ⟨i, rem, hRemPos, hSum, hEq, hCov⟩
  · cases hVar
  · cases rem with
    | zero => omega
    | succ rem' =>
      simp only [rightFrom] at hEq
      injection hEq with ha hb
      subst ha hb
      have hiLt : i < n := by omega
      have hHeadEq : sA = sigmaR i := by simpa [evalIff] using hsA.symm
      have hCovLeI : forall j, j <= i -> (sigmaR j, .var j) ∈ ctx' := by
        intro j hj
        by_cases hji : j = i
        · subst hji
          rw [← hHeadEq]
          exact List.Mem.head _
        · exact List.Mem.tail _ (List.Mem.tail _ (hCov j (by omega)))
      constructor
      · refine ⟨hsA, Or.inl ⟨i, hiLt, rfl, hCovLeI⟩⟩
      · cases rem' with
        | zero =>
          simp only [rightFrom] at hsB ⊢
          have hi1Eq : i + 1 = n - 1 := by omega
          have hi1Lt : i + 1 < n := by omega
          have hTailEq : sB = sigmaR (i + 1) := by simpa [evalIff] using hsB.symm
          refine ⟨hsB, Or.inl ⟨i + 1, hi1Lt, rfl, ?_⟩⟩
          intro j hj
          by_cases hjTop : j = i + 1
          · subst hjTop
            rw [← hTailEq]
            exact List.Mem.tail _ (List.Mem.head _)
          · exact hCovLeI j (by omega)
        | succ r2 =>
          refine ⟨hsB, Or.inr ⟨i + 1, r2 + 1, by omega, by omega, rfl, ?_⟩⟩
          intro j hj
          exact hCovLeI j (by omega)

/-- Symmetrically, decomposing an `LFormulaInv` compound formula `(s, .iff a b)`
    preserves `LFormulaInv` on both `(sA, a)` and `(sB, b)`! -/
theorem step_lFormulaInv {n : Nat} {sigmaL : Nat -> Bool} {ctx : List SignedForm}
    {s : Bool} {a b : IffForm}
    (hInv : LFormulaInv n sigmaL ctx (s, .iff a b))
    (sA sB : Bool) (hsA : evalIff sigmaL a = sA) (hsB : evalIff sigmaL b = sB) :
    let ctx' := (sA, a) :: (sB, b) :: ctx
    LFormulaInv n sigmaL ctx' (sA, a) /\ LFormulaInv n sigmaL ctx' (sB, b) := by
  intro ctx'
  rcases hInv.2 with ⟨k, _, hVar, _⟩ | ⟨j, hjPos, hjLt, hEq, hCov⟩
  · cases hVar
  · cases j with
    | zero => omega
    | succ m =>
      simp only [leftPrefix] at hEq
      injection hEq with ha hb
      subst ha hb
      have hm1Lt : m + 1 < n := hjLt
      have hRightEq : sB = sigmaL (m + 1) := by simpa [evalIff] using hsB.symm
      have hCovGeM1 : forall t, m + 1 <= t -> t < n -> (sigmaL t, .var t) ∈ ctx' := by
        intro t ht1 ht2
        by_cases htm : t = m + 1
        · subst htm
          rw [← hRightEq]
          exact List.Mem.tail _ (List.Mem.head _)
        · exact List.Mem.tail _ (List.Mem.tail _ (hCov t (by omega) ht2))
      refine ⟨?_, hsB, Or.inl ⟨m + 1, hm1Lt, rfl, hCovGeM1⟩⟩
      cases m with
      | zero =>
        simp only [leftPrefix] at hsA ⊢
        have hLeftEq : sA = sigmaL 0 := by simpa [evalIff] using hsA.symm
        refine ⟨hsA, Or.inl ⟨0, by omega, rfl, ?_⟩⟩
        intro t _ ht2
        by_cases ht0 : t = 0
        · subst ht0
          rw [← hLeftEq]
          exact List.Mem.head _
        · exact hCovGeM1 t (by omega) ht2
      | succ m' =>
        refine ⟨hsA, Or.inr ⟨m' + 1, by omega, by omega, rfl, ?_⟩⟩
        intro t ht1 ht2
        exact hCovGeM1 t (by omega) ht2

/-- Routing Theorem: given ANY Smullyan tableau `T : SmullyanTableau ctx` and ANY
    pair `(sigmaR, sigmaL)` satisfying `BranchInv n sigmaR sigmaL ctx`, there exists
    a closed leaf `lctx ∈ leafContexts T` satisfying BOTH `BranchInv n sigmaR sigmaL lctx`
    AND `(exists f, (true, f) ∈ lctx /\ (false, f) ∈ lctx)`. -/
theorem route_to_sound_closed_leaf {n : Nat} (sigmaR sigmaL : Nat -> Bool) :
    {ctx : List SignedForm} -> (T : SmullyanTableau ctx) ->
    BranchInv n sigmaR sigmaL ctx ->
    exists lctx : List SignedForm,
      lctx ∈ leafContexts T /\
      BranchInv n sigmaR sigmaL lctx /\
      (exists f : IffForm, (true, f) ∈ lctx /\ (false, f) ∈ lctx)
  | ctx, .close _ f hT hF, hInv =>
    ⟨ctx, List.Mem.head _, hInv, ⟨f, hT, hF⟩⟩
  | ctx, .splitT _ a b hMem l r, hInv => by
    have hSub : forall (sA sB : Bool) (x : SignedForm),
        x ∈ ctx -> x ∈ ((sA, a) :: (sB, b) :: ctx) :=
      fun _ _ _ hx => List.Mem.tail _ (List.Mem.tail _ hx)
    rcases hInv (true, .iff a b) hMem with hR | hL
    · have hab : (evalIff sigmaR a == evalIff sigmaR b) = true := hR.1
      cases ha : evalIff sigmaR a <;> cases hb : evalIff sigmaR b
      · -- route right (`false, false`)
        have ⟨hRa, hRb⟩ := step_rFormulaInv hR false false ha hb
        have hInvR : BranchInv n sigmaR sigmaL ((false, a) :: (false, b) :: ctx) := by
          intro sf hsf
          cases hsf with
          | head => exact Or.inl hRa
          | tail _ h2 =>
            cases h2 with
            | head => exact Or.inl hRb
            | tail _ h3 =>
              rcases hInv sf h3 with hr | hl
              · exact Or.inl (rFormulaInv_weaken (hSub false false) hr)
              · exact Or.inr (lFormulaInv_weaken (hSub false false) hl)
        obtain ⟨lctx, hMemR, hInvL, hCl⟩ := route_to_sound_closed_leaf sigmaR sigmaL r hInvR
        exact ⟨lctx, List.mem_append_right _ hMemR, hInvL, hCl⟩
      · rw [ha, hb] at hab; contradiction
      · rw [ha, hb] at hab; contradiction
      · -- route left (`true, true`)
        have ⟨hRa, hRb⟩ := step_rFormulaInv hR true true ha hb
        have hInvL' : BranchInv n sigmaR sigmaL ((true, a) :: (true, b) :: ctx) := by
          intro sf hsf
          cases hsf with
          | head => exact Or.inl hRa
          | tail _ h2 =>
            cases h2 with
            | head => exact Or.inl hRb
            | tail _ h3 =>
              rcases hInv sf h3 with hr | hl
              · exact Or.inl (rFormulaInv_weaken (hSub true true) hr)
              · exact Or.inr (lFormulaInv_weaken (hSub true true) hl)
        obtain ⟨lctx, hMemL, hInvL, hCl⟩ := route_to_sound_closed_leaf sigmaR sigmaL l hInvL'
        exact ⟨lctx, List.mem_append_left _ hMemL, hInvL, hCl⟩
    · have hab : (evalIff sigmaL a == evalIff sigmaL b) = true := hL.1
      cases ha : evalIff sigmaL a <;> cases hb : evalIff sigmaL b
      · have ⟨hLa, hLb⟩ := step_lFormulaInv hL false false ha hb
        have hInvR : BranchInv n sigmaR sigmaL ((false, a) :: (false, b) :: ctx) := by
          intro sf hsf
          cases hsf with
          | head => exact Or.inr hLa
          | tail _ h2 =>
            cases h2 with
            | head => exact Or.inr hLb
            | tail _ h3 =>
              rcases hInv sf h3 with hr | hl
              · exact Or.inl (rFormulaInv_weaken (hSub false false) hr)
              · exact Or.inr (lFormulaInv_weaken (hSub false false) hl)
        obtain ⟨lctx, hMemR, hInvL, hCl⟩ := route_to_sound_closed_leaf sigmaR sigmaL r hInvR
        exact ⟨lctx, List.mem_append_right _ hMemR, hInvL, hCl⟩
      · rw [ha, hb] at hab; contradiction
      · rw [ha, hb] at hab; contradiction
      · have ⟨hLa, hLb⟩ := step_lFormulaInv hL true true ha hb
        have hInvL' : BranchInv n sigmaR sigmaL ((true, a) :: (true, b) :: ctx) := by
          intro sf hsf
          cases hsf with
          | head => exact Or.inr hLa
          | tail _ h2 =>
            cases h2 with
            | head => exact Or.inr hLb
            | tail _ h3 =>
              rcases hInv sf h3 with hr | hl
              · exact Or.inl (rFormulaInv_weaken (hSub true true) hr)
              · exact Or.inr (lFormulaInv_weaken (hSub true true) hl)
        obtain ⟨lctx, hMemL, hInvL, hCl⟩ := route_to_sound_closed_leaf sigmaR sigmaL l hInvL'
        exact ⟨lctx, List.mem_append_left _ hMemL, hInvL, hCl⟩
  | ctx, .splitF _ a b hMem l r, hInv => by
    have hSub : forall (sA sB : Bool) (x : SignedForm),
        x ∈ ctx -> x ∈ ((sA, a) :: (sB, b) :: ctx) :=
      fun _ _ _ hx => List.Mem.tail _ (List.Mem.tail _ hx)
    rcases hInv (false, .iff a b) hMem with hR | hL
    · have hab : (evalIff sigmaR a == evalIff sigmaR b) = false := hR.1
      cases ha : evalIff sigmaR a <;> cases hb : evalIff sigmaR b
      · rw [ha, hb] at hab; contradiction
      · -- `a = false, b = true` -> right
        have ⟨hRa, hRb⟩ := step_rFormulaInv hR false true ha hb
        have hInvR : BranchInv n sigmaR sigmaL ((false, a) :: (true, b) :: ctx) := by
          intro sf hsf
          cases hsf with
          | head => exact Or.inl hRa
          | tail _ h2 =>
            cases h2 with
            | head => exact Or.inl hRb
            | tail _ h3 =>
              rcases hInv sf h3 with hr | hl
              · exact Or.inl (rFormulaInv_weaken (hSub false true) hr)
              · exact Or.inr (lFormulaInv_weaken (hSub false true) hl)
        obtain ⟨lctx, hMemR, hInvL, hCl⟩ := route_to_sound_closed_leaf sigmaR sigmaL r hInvR
        exact ⟨lctx, List.mem_append_right _ hMemR, hInvL, hCl⟩
      · -- `a = true, b = false` -> left
        have ⟨hRa, hRb⟩ := step_rFormulaInv hR true false ha hb
        have hInvL' : BranchInv n sigmaR sigmaL ((true, a) :: (false, b) :: ctx) := by
          intro sf hsf
          cases hsf with
          | head => exact Or.inl hRa
          | tail _ h2 =>
            cases h2 with
            | head => exact Or.inl hRb
            | tail _ h3 =>
              rcases hInv sf h3 with hr | hl
              · exact Or.inl (rFormulaInv_weaken (hSub true false) hr)
              · exact Or.inr (lFormulaInv_weaken (hSub true false) hl)
        obtain ⟨lctx, hMemL, hInvL, hCl⟩ := route_to_sound_closed_leaf sigmaR sigmaL l hInvL'
        exact ⟨lctx, List.mem_append_left _ hMemL, hInvL, hCl⟩
      · rw [ha, hb] at hab; contradiction
    · have hab : (evalIff sigmaL a == evalIff sigmaL b) = false := hL.1
      cases ha : evalIff sigmaL a <;> cases hb : evalIff sigmaL b
      · rw [ha, hb] at hab; contradiction
      · have ⟨hLa, hLb⟩ := step_lFormulaInv hL false true ha hb
        have hInvR : BranchInv n sigmaR sigmaL ((false, a) :: (true, b) :: ctx) := by
          intro sf hsf
          cases hsf with
          | head => exact Or.inr hLa
          | tail _ h2 =>
            cases h2 with
            | head => exact Or.inr hLb
            | tail _ h3 =>
              rcases hInv sf h3 with hr | hl
              · exact Or.inl (rFormulaInv_weaken (hSub false true) hr)
              · exact Or.inr (lFormulaInv_weaken (hSub false true) hl)
        obtain ⟨lctx, hMemR, hInvL, hCl⟩ := route_to_sound_closed_leaf sigmaR sigmaL r hInvR
        exact ⟨lctx, List.mem_append_right _ hMemR, hInvL, hCl⟩
      · have ⟨hLa, hLb⟩ := step_lFormulaInv hL true false ha hb
        have hInvL' : BranchInv n sigmaR sigmaL ((true, a) :: (false, b) :: ctx) := by
          intro sf hsf
          cases hsf with
          | head => exact Or.inr hLa
          | tail _ h2 =>
            cases h2 with
            | head => exact Or.inr hLb
            | tail _ h3 =>
              rcases hInv sf h3 with hr | hl
              · exact Or.inl (rFormulaInv_weaken (hSub true false) hr)
              · exact Or.inr (lFormulaInv_weaken (hSub true false) hl)
        obtain ⟨lctx, hMemL, hInvL, hCl⟩ := route_to_sound_closed_leaf sigmaR sigmaL l hInvL'
        exact ⟨lctx, List.mem_append_left _ hMemL, hInvL, hCl⟩
      · rw [ha, hb] at hab; contradiction

/-! ### Twisted Assignment Parameterization and Untagged Leaf Decoding -/

/-- Lookup bit `j` in a bitlist `u` (defaulting to `false`). -/
def bitAt : List Bool -> Nat -> Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k + 1 => bitAt bs k

theorem bitAt_eq_of_list_eq {u v : List Bool} (hu : u.length = m) (hv : v.length = m)
    (hPt : forall j, j < m -> bitAt u j = bitAt v j) : u = v := by
  revert v m
  induction u with
  | nil =>
    intro m v hu hv _
    subst hu
    cases v with
    | nil => rfl
    | cons _ _ => simp at hv
  | cons a as ih =>
    intro m v hu hv hPt
    cases v with
    | nil => subst hv; simp at hu
    | cons b bs =>
      cases m with
      | zero => simp at hu
      | succ k =>
        have h0 : a = b := hPt 0 (Nat.zero_lt_succ k)
        have hRest : as = bs := ih (by simpa using hu) (by simpa using hv)
          (fun j hj => hPt (j + 1) (Nat.succ_lt_succ hj))
        rw [h0, hRest]

/-- Given `u : List Bool` of length `r + 2`, build the unique environment `sigmaR`
    on `{0, ..., r + 2}` agreeing with `u` on `0 .. r + 1` and setting bit `r + 2`
    so that `evalIff sigmaR (rightFrom 0 (r + 2)) = true`. -/
def evenEnvOfBits (r : Nat) (u : List Bool) : Nat -> Bool :=
  let pre : Nat -> Bool := bitAt u
  let lastBit : Bool := evalIff pre (rightFrom 0 (r + 1))
  updEnv pre (r + 2) lastBit

theorem evalIff_rightFrom_cong {e1 e2 : Nat -> Bool} :
    forall (start rem : Nat),
      (forall j, start <= j -> j <= start + rem -> e1 j = e2 j) ->
      evalIff e1 (rightFrom start rem) = evalIff e2 (rightFrom start rem)
  | start, 0, hAg => hAg start (Nat.le_refl _) (by omega)
  | start, k + 1, hAg => by
    simp only [rightFrom, evalIff]
    rw [hAg start (Nat.le_refl _) (by omega),
        evalIff_rightFrom_cong (start + 1) k (fun j h1 h2 => hAg j (by omega) (by omega))]

theorem evenEnvOfBits_agrees (r : Nat) (u : List Bool) (j : Nat) (hj : j < r + 2) :
    evenEnvOfBits r u j = bitAt u j := by
  unfold evenEnvOfBits updEnv
  have hne : j ≠ r + 2 := by omega
  rw [beq_false_of_ne hne]
  simp

theorem evenEnvOfBits_eval_true (r : Nat) (u : List Bool) :
    evalIff (evenEnvOfBits r u) (rightFrom 0 (r + 2)) = true := by
  rw [eval_rightFrom_snoc (evenEnvOfBits r u) 0 (r + 1)]
  have hPre : evalIff (evenEnvOfBits r u) (rightFrom 0 (r + 1)) =
      evalIff (bitAt u) (rightFrom 0 (r + 1)) := by
    apply evalIff_rightFrom_cong
    intro j _ hj2
    exact evenEnvOfBits_agrees r u j (by omega)
  have hLast : evenEnvOfBits r u (0 + (r + 1) + 1) = evalIff (bitAt u) (rightFrom 0 (r + 1)) := by
    have hIdx : 0 + (r + 1) + 1 = r + 2 := by omega
    rw [hIdx]
    simp [evenEnvOfBits, updEnv]
  rw [hPre, hLast, beq_self_eq_true]

theorem evalIff_leftPrefix_flip (env : Nat -> Bool) :
    forall (m idx : Nat), idx <= m ->
      evalIff (updEnv env idx (!env idx)) (leftPrefix m) = !(evalIff env (leftPrefix m))
  | 0, idx, hle => by
    have h0 : idx = 0 := by omega
    subst h0
    simp [leftPrefix, evalIff, updEnv]
  | k + 1, idx, hle => by
    simp only [leftPrefix, evalIff]
    by_cases hTop : idx = k + 1
    · subst hTop
      have hSub : evalIff (updEnv env (k + 1) (!env (k + 1))) (leftPrefix k) =
          evalIff env (leftPrefix k) := by
        rw [← eval_rightFrom_eq_leftPrefix, ← eval_rightFrom_eq_leftPrefix]
        apply evalIff_rightFrom_cong
        intro j _ hj2
        unfold updEnv
        have hne : j ≠ k + 1 := by omega
        rw [beq_false_of_ne hne]; simp
      have hVar : updEnv env (k + 1) (!env (k + 1)) (k + 1) = !env (k + 1) := by
        simp [updEnv]
      rw [hSub, hVar]
      cases evalIff env (leftPrefix k) <;> cases env (k + 1) <;> rfl
    · have hlt : idx <= k := by omega
      have hVar : updEnv env idx (!env idx) (k + 1) = env (k + 1) := by
        unfold updEnv
        have hne : k + 1 ≠ idx := by omega
        rw [beq_false_of_ne hne]; simp
      rw [evalIff_leftPrefix_flip env k idx hlt, hVar]
      cases evalIff env (leftPrefix k) <;> cases env (k + 1) <;> rfl

/-- Boolean membership test for `SignedForm` in `lctx`. -/
def hasSigned (lctx : List SignedForm) (s : Bool) (f : IffForm) : Bool :=
  decide ((s, f) ∈ lctx)

/-- Decode the unique flipped variable index `idx : Fin (r + 3)` from an untagged
    closed leaf context `lctx`: scan `0 .. r + 2` for the unique `i` having BOTH
    `(true, .var i)` and `(false, .var i)` in `lctx`. -/
def decodeFlippedIdx (r : Nat) (lctx : List SignedForm) : Fin (r + 3) :=
  let rec findIdx : (k : Nat) -> k <= r + 3 -> Fin (r + 3)
    | 0, _ => ⟨0, by omega⟩
    | k + 1, hk =>
        let idx : Fin (r + 3) := ⟨k, hk⟩
        if hasSigned lctx true (.var k) && hasSigned lctx false (.var k) then idx
        else findIdx k (Nat.le_of_lt hk)
  findIdx (r + 3) (Nat.le_refl _)

theorem decodeFlippedIdx_eq_unique (r : Nat) (lctx : List SignedForm) (target : Fin (r + 3))
    (hBoth : hasSigned lctx true (.var target.val) = true /\
             hasSigned lctx false (.var target.val) = true)
    (hOnly : forall k : Nat, k < r + 3 ->
      hasSigned lctx true (.var k) = true ->
      hasSigned lctx false (.var k) = true -> k = target.val) :
    decodeFlippedIdx r lctx = target := by
  unfold decodeFlippedIdx
  have hAux : forall (m : Nat) (hm : m <= r + 3), target.val < m ->
      decodeFlippedIdx.findIdx r lctx m hm = target := by
    intro m
    induction m with
    | zero => intro _ hlt; omega
    | succ k ih =>
      intro hk hlt
      simp only [decodeFlippedIdx.findIdx]
      by_cases hkt : k = target.val
      · subst hkt
        rw [hBoth.1, hBoth.2]
        simp
      · cases hTest : (hasSigned lctx true (.var k) && hasSigned lctx false (.var k))
        · simp
          exact ih (Nat.le_of_lt hk) (by omega)
        · simp [Bool.and_eq_true] at hTest
          exfalso
          exact hkt (hOnly k hk hTest.1 hTest.2)
  exact hAux (r + 3) (Nat.le_refl _) target.isLt

/-- Reconstruct the `r + 2` prefix bits `u : List Bool` from an untagged leaf context
    `lctx` once `idx = decodeFlippedIdx r lctx` is recovered! -/
def buildBitsAux (n : Nat) (bitFn : Nat -> Bool) : Nat -> List Bool
  | 0 => []
  | k + 1 => buildBitsAux n bitFn k ++ [bitFn k]

/-- Actually simpler top-down bitlist builder `[bitFn 0, bitFn 1, ..., bitFn (len - 1)]`: -/
def tabulateBits (bitFn : Nat -> Bool) : (start count : Nat) -> List Bool
  | _, 0 => []
  | start, c + 1 => bitFn start :: tabulateBits bitFn (start + 1) c

theorem tabulateBits_eq_list (bitFn : Nat -> Bool) :
    forall (u : List Bool) (start : Nat),
      (forall j, j < u.length -> bitFn (start + j) = bitAt u j) ->
      tabulateBits bitFn start u.length = u
  | [], _, _ => rfl
  | b :: bs, start, hAg => by
    simp only [List.length_cons, tabulateBits]
    have h0 : bitFn start = b := by
      have := hAg 0 (Nat.zero_lt_succ bs.length)
      simpa [bitAt] using this
    have hTail : tabulateBits bitFn (start + 1) bs.length = bs := by
      apply tabulateBits_eq_list bitFn bs (start + 1)
      intro j hj
      have := hAg (j + 1) (Nat.succ_lt_succ hj)
      have hIdx : start + (j + 1) = start + 1 + j := by omega
      rw [← hIdx, this]
      rfl
    rw [h0, hTail]

/-- Compute parity (XOR of `true`s, starting from `true` for even-False equivalence!)
    so that if we know `sigma j` for all `j != idx` in `0 .. r + 2`, the missing bit
    `sigma idx` making `evalIff sigma (rightFrom 0 (r + 2)) = true` is recovered!
    Even cleaner: try `b = false` and `b = true` for `sigma idx`! Since flipping
    `idx` flips `evalIff _ (rightFrom 0 (r + 2))`, `sigma idx = true` iff setting
    `idx |-> true` makes `evalIff _ (rightFrom 0 (r + 2)) = true`!! -/
def decodePair (r : Nat) (lctx : List SignedForm) : List Bool × Fin (r + 3) :=
  let idx : Fin (r + 3) := decodeFlippedIdx r lctx
  let knownEnv : Nat -> Bool := fun j => hasSigned lctx true (.var j)
  let tryTrue := updEnv knownEnv idx.val true
  let recoveredIdxBit : Bool :=
    if evalIff tryTrue (rightFrom 0 (r + 2)) then true else false
  let fullEnv : Nat -> Bool := updEnv knownEnv idx.val recoveredIdxBit
  (tabulateBits fullEnv 0 (r + 2), idx)

/-- Exact Left-Inverse Theorem at Closed Leaves:
    For EVERY `u : List Bool` with `u.length = r + 2` and EVERY `idx : Fin (r + 3)`,
    routing `(sigmaR, sigmaL)` through ANY closed Smullyan tableau
    `T : SmullyanTableau [(true, rightFrom 0 (r + 2)), (false, leftPrefix (r + 2))]`
    reaches a leaf `lctx ∈ leafContexts T` satisfying `decodePair r lctx = (u, idx)`! -/
theorem decodePair_reconstructs_at_routed_leaf (r : Nat)
    (T : SmullyanTableau [(true, rightFrom 0 (r + 2)), (false, leftPrefix (r + 2))])
    (u : List Bool) (hu : u.length = r + 2) (idx : Fin (r + 3)) :
    exists lctx : List SignedForm,
      lctx ∈ leafContexts T /\ decodePair r lctx = (u, idx) := by
  let n := r + 3
  let sigmaR := evenEnvOfBits r u
  let sigmaL := updEnv sigmaR idx.val (!sigmaR idx.val)
  have hRTrue : evalIff sigmaR (rightFrom 0 (r + 2)) = true := evenEnvOfBits_eval_true r u
  have hLFalse : evalIff sigmaL (leftPrefix (r + 2)) = false := by
    dsimp only [sigmaL]
    rw [evalIff_leftPrefix_flip sigmaR (r + 2) idx.val (by omega),
        ← eval_rightFrom_eq_leftPrefix sigmaR (r + 2), hRTrue]
    rfl
  have hRootInv : BranchInv n sigmaR sigmaL [(true, rightFrom 0 (r + 2)), (false, leftPrefix (r + 2))] := by
    intro sf hsf
    cases hsf with
    | head =>
      left
      refine ⟨hRTrue, Or.inr ⟨0, r + 2, by omega, by omega, rfl, fun _ hj => by omega⟩⟩
    | tail _ h2 =>
      cases h2 with
      | head =>
        right
        refine ⟨hLFalse, Or.inr ⟨r + 2, by omega, by omega, rfl, fun _ h1 h2 => by omega⟩⟩
      | tail _ h3 => cases h3
  obtain ⟨lctx, hMemLeaf, hLeafInv, ⟨f, hTf, hFf⟩⟩ :=
    route_to_sound_closed_leaf (n := n) sigmaR sigmaL T hRootInv
  refine ⟨lctx, hMemLeaf, ?_⟩
  -- 1. Check how `lctx` closed on `(true, f)` and `(false, f)`:
  have hTInv := hLeafInv (true, f) hTf
  have hFInv := hLeafInv (false, f) hFf
  -- Cannot both be `RFormulaInv` or both `LFormulaInv`:
  have hCross : (RFormulaInv n sigmaR lctx (true, f) /\ LFormulaInv n sigmaL lctx (false, f)) \/
                (LFormulaInv n sigmaL lctx (true, f) /\ RFormulaInv n sigmaR lctx (false, f)) := by
    rcases hTInv with hTR | hTL <;> rcases hFInv with hFR | hFL
    · exfalso; have e1 := hTR.1; have e2 := hFR.1; dsimp at e1 e2; rw [e1] at e2; contradiction
    · left; exact ⟨hTR, hFL⟩
    · right; exact ⟨hTL, hFR⟩
    · exfalso; have e1 := hTL.1; have e2 := hFL.1; dsimp at e1 e2; rw [e1] at e2; contradiction
  have hIsRL : IsRSub n f /\ IsLSub n f := by
    rcases hCross with ⟨hR, hL⟩ | ⟨hL, hR⟩
    · exact ⟨rFormulaInv_to_isRSub hR, lFormulaInv_to_isLSub hL⟩
    · exact ⟨rFormulaInv_to_isRSub hR, lFormulaInv_to_isLSub hL⟩
  -- Since `n = r + 3 >= 3`, `f` MUST be atomic (`f = .var k`), and `sigmaR k != sigmaL k`, forcing `k = idx.val`!
  have hfVar : f = .var idx.val := by
    cases f with
    | iff a b =>
      exfalso
      exact not_both_rsub_lsub_compound (by omega : 3 <= n) a b hIsRL.1 hIsRL.2
    | var k =>
      have hDiff : sigmaR k ≠ sigmaL k := by
        rcases hCross with ⟨hR, hL⟩ | ⟨hL, hR⟩
        · have e1 : sigmaR k = true := hR.1
          have e2 : sigmaL k = false := hL.1
          rw [e1, e2]; decide
        · have e1 : sigmaL k = true := hL.1
          have e2 : sigmaR k = false := hR.1
          rw [e2, e1]; decide
      by_cases hk : k = idx.val
      · rw [hk]
      · exfalso
        have hSame : sigmaL k = sigmaR k := by
          dsimp [sigmaL, updEnv]
          rw [beq_false_of_ne hk]; simp
        exact hDiff hSame.symm
  subst hfVar
  -- 2. Every variable `k < n` with both signs in `lctx` must equal `idx.val`:
  have hOnlyIdx : forall k : Nat, k < r + 3 ->
      hasSigned lctx true (.var k) = true ->
      hasSigned lctx false (.var k) = true -> k = idx.val := by
    intro k _ hTk hFk
    have mT : (true, .var k) ∈ lctx := of_decide_eq_true hTk
    have mF : (false, .var k) ∈ lctx := of_decide_eq_true hFk
    by_cases hk : k = idx.val
    · exact hk
    · exfalso
      have hSame : sigmaL k = sigmaR k := by
        dsimp [sigmaL, updEnv]; rw [beq_false_of_ne hk]; simp
      have vT : sigmaR k = true := by
        rcases hLeafInv (true, .var k) mT with hR | hL
        · exact hR.1
        · have : sigmaL k = true := hL.1; rw [← hSame]; exact this
      have vF : sigmaR k = false := by
        rcases hLeafInv (false, .var k) mF with hR | hL
        · exact hR.1
        · have : sigmaL k = false := hL.1; rw [← hSame]; exact this
      rw [vT] at vF
      contradiction
  have hIdxDec : decodeFlippedIdx r lctx = idx :=
    decodeFlippedIdx_eq_unique r lctx idx
      ⟨decide_eq_true hTf, decide_eq_true hFf⟩ hOnlyIdx
  -- 3. For every `j < r + 3` with `j ≠ idx.val`, `(sigmaR j, .var j) ∈ lctx` AND `(!sigmaR j, .var j) ∉ lctx`,
  -- so `hasSigned lctx true (.var j) = sigmaR j`!
  have hPrefixCov : forall j, j <= idx.val -> (sigmaR j, .var j) ∈ lctx := by
    have hRVar : exists s, RFormulaInv n sigmaR lctx (s, .var idx.val) := by
      rcases hCross with ⟨hR, _⟩ | ⟨_, hR⟩
      · exact ⟨true, hR⟩
      · exact ⟨false, hR⟩
    obtain ⟨s, _, hDisj⟩ := hRVar
    rcases hDisj with ⟨k, _, hEq, hCov⟩ | ⟨i, rem, hRemPos, _, hEq, _⟩
    · injection hEq with hk; subst hk; exact hCov
    · cases rem with
      | zero => omega
      | succ _ => simp [rightFrom] at hEq
  have hSuffixCov : forall j, idx.val <= j -> j < r + 3 -> (sigmaL j, .var j) ∈ lctx := by
    have hLVar : exists s, LFormulaInv n sigmaL lctx (s, .var idx.val) := by
      rcases hCross with ⟨_, hL⟩ | ⟨hL, _⟩
      · exact ⟨false, hL⟩
      · exact ⟨true, hL⟩
    obtain ⟨s, _, hDisj⟩ := hLVar
    rcases hDisj with ⟨k, _, hEq, hCov⟩ | ⟨j0, hj0Pos, _, hEq, _⟩
    · injection hEq with hk; subst hk; exact hCov
    · cases j0 with
      | zero => omega
      | succ _ => simp [leftPrefix] at hEq
  have hKnownOther : forall j, j < r + 3 -> j ≠ idx.val ->
      hasSigned lctx true (.var j) = sigmaR j := by
    intro j hjLt hjNe
    have hMemSig : (sigmaR j, .var j) ∈ lctx := by
      by_cases hle : j <= idx.val
      · exact hPrefixCov j hle
      · have hSame : sigmaL j = sigmaR j := by
          dsimp [sigmaL, updEnv]; rw [beq_false_of_ne hjNe]; simp
        rw [← hSame]
        exact hSuffixCov j (by omega) hjLt
    cases hSig : sigmaR j
    · rw [hSig] at hMemSig
      cases hHasT : hasSigned lctx true (.var j)
      · rfl
      · exfalso
        exact hjNe (hOnlyIdx j hjLt hHasT (decide_eq_true hMemSig))
    · rw [hSig] at hMemSig
      exact decide_eq_true hMemSig
  -- 4. Show `decodePair r lctx = (u, idx)`:
  unfold decodePair
  simp only [hIdxDec]
  let knownEnv : Nat -> Bool := fun j => hasSigned lctx true (.var j)
  let tryTrue := updEnv knownEnv idx.val true
  have hTryCong : evalIff tryTrue (rightFrom 0 (r + 2)) =
      evalIff (updEnv sigmaR idx.val true) (rightFrom 0 (r + 2)) := by
    apply evalIff_rightFrom_cong
    intro j _ hj2
    by_cases hji : j = idx.val
    · subst hji; simp [tryTrue, updEnv]
    · simp only [tryTrue, updEnv, beq_false_of_ne hji]
      exact hKnownOther j (by omega) hji
  have hRecBit : (if evalIff tryTrue (rightFrom 0 (r + 2)) then true else false) = sigmaR idx.val := by
    rw [hTryCong]
    cases hBit : sigmaR idx.val
    · -- `sigmaR idx.val = false`, so `updEnv sigmaR idx.val true = sigmaL`!
      have hEqL : updEnv sigmaR idx.val true = sigmaL := by
        funext x
        dsimp [sigmaL, updEnv]
        rw [hBit]; rfl
      rw [hEqL, eval_rightFrom_eq_leftPrefix, hLFalse]
      rfl
    · -- `sigmaR idx.val = true`, so `updEnv sigmaR idx.val true = sigmaR`!
      have hEqR : updEnv sigmaR idx.val true = sigmaR := by
        funext x
        unfold updEnv
        by_cases hx : x = idx.val
        · subst hx; simp [hBit]
        · rw [beq_false_of_ne hx]; simp
      rw [hEqR, hRTrue]
      rfl
  rw [hRecBit]
  have hTab : tabulateBits (updEnv knownEnv idx.val (sigmaR idx.val)) 0 (r + 2) = u := by
    rw [← hu]
    apply tabulateBits_eq_list
    intro j hj
    rw [hu] at hj
    simp only [Nat.zero_add]
    have hValEq : updEnv knownEnv idx.val (sigmaR idx.val) j = sigmaR j := by
      by_cases hji : j = idx.val
      · subst hji; simp [updEnv]
      · simp only [updEnv, beq_false_of_ne hji]
        exact hKnownOther j (by omega) hji
    rw [hValEq]
    exact evenEnvOfBits_agrees r u j hj
  rw [hTab]

/-! ### Finite `Nodup` Enumeration and Cardinality Injection Bound -/

/-- Simple `Nodup` predicate on lists (`Init` only). -/
inductive ListNodup {α : Type u} : List α -> Prop
  | nil : ListNodup []
  | cons {a : α} {as : List α} : (a ∉ as) -> ListNodup as -> ListNodup (a :: as)

/-- Remove ONLY the first occurrence of `a` from `zs` (`DecidableEq α`). -/
def eraseFirst {α : Type u} [DecidableEq α] (a : α) : List α -> List α
  | [] => []
  | z :: zs => if z = a then zs else z :: eraseFirst a zs

theorem eraseFirst_length_succ {α : Type u} [DecidableEq α] (a : α) :
    forall (zs : List α), a ∈ zs -> (eraseFirst a zs).length + 1 = zs.length
  | [], h => by cases h
  | z :: zs, h => by
    simp only [eraseFirst]
    by_cases hza : z = a
    · simp [hza]
    · simp only [hza, ite_false, List.length_cons]
      cases h with
      | head => exact False.elim (hza rfl)
      | tail _ hMem =>
        have ih := eraseFirst_length_succ a zs hMem
        omega

theorem mem_eraseFirst_of_ne {α : Type u} [DecidableEq α] {x a : α} (hne : x ≠ a) :
    forall (zs : List α), x ∈ zs -> x ∈ eraseFirst a zs
  | [], h => by cases h
  | z :: zs, h => by
    simp only [eraseFirst]
    by_cases hza : z = a
    · simp only [hza, ite_true]
      cases h with
      | head => exact False.elim (hne hza)
      | tail _ hMem => exact hMem
    · simp only [hza, ite_false]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hMem => exact List.Mem.tail _ (mem_eraseFirst_of_ne hne zs hMem)

/-- Elementary Pigeonhole Lemma: if `xs` has no duplicates and every element of `xs`
    appears in `zs`, then `xs.length <= zs.length`. -/
theorem nodup_subset_length_le {α : Type u} [DecidableEq α] :
    forall {xs : List α}, ListNodup xs ->
      forall (zs : List α), (forall x, x ∈ xs -> x ∈ zs) -> xs.length <= zs.length
  | _, .nil, zs, _ => Nat.zero_le zs.length
  | _, @ListNodup.cons _ a rest hNotMem hNdRest, zs, hSub => by
    have haIn : a ∈ zs := hSub a (List.Mem.head _)
    have hLen := eraseFirst_length_succ a zs haIn
    have hSubRest : forall x, x ∈ rest -> x ∈ eraseFirst a zs := by
      intro x hxRest
      have hxNe : x ≠ a := fun hEq => hNotMem (hEq ▸ hxRest)
      exact mem_eraseFirst_of_ne hxNe zs (hSub x (List.Mem.tail _ hxRest))
    have ih := nodup_subset_length_le hNdRest (eraseFirst a zs) hSubRest
    simp only [List.length_cons]
    omega

/-- Enumerate all `2^k` bitlists of length `k`. -/
def allBitLists : Nat -> List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBitLists k).map (false :: ·) ++ (allBitLists k).map (true :: ·)

theorem allBitLists_length : forall (k : Nat), (allBitLists k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    simp [allBitLists, allBitLists_length k, Nat.pow_succ]
    omega

theorem allBitLists_elem_len : forall (k : Nat) (u : List Bool),
    u ∈ allBitLists k -> u.length = k
  | 0, u, hu => by
    simp [allBitLists] at hu
    subst hu; rfl
  | k + 1, u, hu => by
    simp [allBitLists] at hu
    rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · simp [allBitLists_elem_len k v hv]
    · simp [allBitLists_elem_len k v hv]

theorem nodup_map_inj {α : Type u} {β : Type v} (f : α -> β)
    (hInj : forall x y, f x = f y -> x = y) :
    forall {xs : List α}, ListNodup xs -> ListNodup (xs.map f)
  | _, .nil => .nil
  | _, .cons hNot hNd => by
    refine .cons ?_ (nodup_map_inj f hInj hNd)
    intro hMem
    rw [List.mem_map] at hMem
    obtain ⟨x, hxIn, hfx⟩ := hMem
    exact hNot (hInj x _ hfx ▸ hxIn)

theorem nodup_append_disj {α : Type u} :
    forall {xs ys : List α}, ListNodup xs -> ListNodup ys ->
      (forall x, x ∈ xs -> x ∉ ys) -> ListNodup (xs ++ ys)
  | _, ys, .nil, hNdy, _ => hNdy
  | _, ys, @ListNodup.cons _ a rest hNot hNdx, hNdy, hDisj => by
    refine .cons ?_ (nodup_append_disj hNdx hNdy (fun x hx => hDisj x (List.Mem.tail _ hx)))
    intro hMem
    have hMem' : a ∈ rest ++ ys := hMem
    rw [List.mem_append] at hMem'
    cases hMem' with
    | inl h1 => exact hNot h1
    | inr h2 => exact hDisj a (List.Mem.head _) h2

theorem allBitLists_nodup : forall (k : Nat), ListNodup (allBitLists k)
  | 0 => .cons (by simp) .nil
  | k + 1 => by
    simp only [allBitLists]
    apply nodup_append_disj
    · exact nodup_map_inj (false :: ·) (fun _ _ h => by injection h) (allBitLists_nodup k)
    · exact nodup_map_inj (true :: ·) (fun _ _ h => by injection h) (allBitLists_nodup k)
    · intro x hx hy
      rw [List.mem_map] at hx hy
      obtain ⟨u, _, rfl⟩ := hx
      obtain ⟨v, _, hEq⟩ := hy
      injection hEq with hBool _
      cases hBool

/-- Enumerate all `n` elements of `Fin n` without duplicates. -/
def allFins : (n : Nat) -> List (Fin n)
  | 0 => []
  | m + 1 => ⟨0, Nat.zero_lt_succ m⟩ :: (allFins m).map Fin.succ

theorem allFins_length : forall (n : Nat), (allFins n).length = n
  | 0 => rfl
  | m + 1 => by simp [allFins, allFins_length m]

theorem allFins_nodup : forall (n : Nat), ListNodup (allFins n)
  | 0 => .nil
  | m + 1 => by
    simp only [allFins]
    refine .cons ?_ (nodup_map_inj Fin.succ (fun x y h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))) (allFins_nodup m))
    intro hMem
    rw [List.mem_map] at hMem
    obtain ⟨i, _, hi⟩ := hMem
    have hv := congrArg Fin.val hi
    simp [Fin.succ] at hv

/-- Cartesian product list `xs × ys` preserving `Nodup` and multiplying lengths. -/
def cartProd {α : Type u} {β : Type v} : List α -> List β -> List (α × β)
  | [], _ => []
  | a :: as, ys => ys.map (fun b => (a, b)) ++ cartProd as ys

theorem cartProd_length {α : Type u} {β : Type v} :
    forall (xs : List α) (ys : List β),
      (cartProd xs ys).length = xs.length * ys.length
  | [], _ => by simp [cartProd]
  | _ :: as, ys => by
    simp [cartProd, cartProd_length as ys, Nat.succ_mul]
    omega

theorem mem_cartProd_fst {α : Type u} {β : Type v} :
    forall {xs : List α} {ys : List β} {p : α × β},
      p ∈ cartProd xs ys -> p.1 ∈ xs
  | [], _, _, h => by cases h
  | a :: as, ys, p, h => by
    simp [cartProd] at h
    rcases h with ⟨b, _, rfl⟩ | hRest
    · exact List.Mem.head _
    · exact List.Mem.tail _ (mem_cartProd_fst hRest)

theorem cartProd_nodup {α : Type u} {β : Type v} :
    forall {xs : List α} {ys : List β},
      ListNodup xs -> ListNodup ys -> ListNodup (cartProd xs ys)
  | _, _, .nil, _ => .nil
  | _, ys, @ListNodup.cons _ a as hNot hNda, hNdy => by
    simp only [cartProd]
    apply nodup_append_disj
    · exact nodup_map_inj (fun b => (a, b)) (fun _ _ h => by injection h) hNdy
    · exact cartProd_nodup hNda hNdy
    · intro p hp1 hp2
      rw [List.mem_map] at hp1
      obtain ⟨b, _, rfl⟩ := hp1
      exact hNot (mem_cartProd_fst hp2)

/-- Theorem 1(b) (Exact `n * 2^(n - 1)` Cut-Free Smullyan Tableau Lower Bound for `n >= 3`):
    For EVERY `r : Nat` (`n = r + 3 >= 3`) and EVERY closed cut-free Smullyan tableau
    `T` refuting `[(true, R_n), (false, L_n)]` (even with arbitrary rule order and
    arbitrary contraction), `leafCount T >= (r + 3) * 2^(r + 2) = n * 2^(n - 1)`. -/
theorem smullyan_lower_bound_exact (r : Nat)
    (T : SmullyanTableau [(true, rightFrom 0 (r + 2)), (false, leftPrefix (r + 2))]) :
    (r + 3) * (2 ^ (r + 2)) <= leafCount T := by
  let pairs := cartProd (allBitLists (r + 2)) (allFins (r + 3))
  have hPairsNd : ListNodup pairs :=
    cartProd_nodup (allBitLists_nodup (r + 2)) (allFins_nodup (r + 3))
  have hPairsLen : pairs.length = (r + 3) * (2 ^ (r + 2)) := by
    dsimp [pairs]
    rw [cartProd_length, allBitLists_length, allFins_length, Nat.mul_comm]
  let decodedLeaves := (leafContexts T).map (decodePair r)
  have hSub : forall p, p ∈ pairs -> p ∈ decodedLeaves := by
    intro ⟨u, idx⟩ hp
    have huMem : u ∈ allBitLists (r + 2) := mem_cartProd_fst hp
    have huLen : u.length = r + 2 := allBitLists_elem_len (r + 2) u huMem
    obtain ⟨lctx, hMemL, hDec⟩ := decodePair_reconstructs_at_routed_leaf r T u huLen idx
    dsimp [decodedLeaves]
    rw [List.mem_map]
    exact ⟨lctx, hMemL, hDec⟩
  have hLe := nodup_subset_length_le hPairsNd decodedLeaves hSub
  have hDecLen : decodedLeaves.length = leafCount T := by
    dsimp [decodedLeaves]
    rw [List.length_map, leafContexts_length T]
  omega

/-- Combined Theorem 1 (Exact Minimum Smullyan Leaf Complexity `n * 2^(n - 1)` for all `n >= 3`):
    Both a closed tableau of `(r + 3) * 2^(r + 2)` leaves exists AND no closed tableau
    has fewer than `(r + 3) * 2^(r + 2)` leaves. -/
theorem smullyan_exact_min_leaves (r : Nat) :
    (exists T : SmullyanTableau [(true, rightFrom 0 (r + 2)), (false, leftPrefix (r + 2))],
      leafCount T = (r + 3) * (2 ^ (r + 2))) /\
    (forall T : SmullyanTableau [(true, rightFrom 0 (r + 2)), (false, leftPrefix (r + 2))],
      (r + 3) * (2 ^ (r + 2)) <= leafCount T) :=
  ⟨smullyan_upper_bound_exact (r + 2), smullyan_lower_bound_exact r⟩

end ReflectiveCompression
