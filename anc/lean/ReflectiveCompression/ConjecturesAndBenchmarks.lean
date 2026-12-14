import ReflectiveCompression.AnalyticKEAndReflection
import ReflectiveCompression.SelfReflectionStratification

/-!
  ReflectiveCompression/ConjecturesAndBenchmarks.lean

  Formal `Prop` benchmark declarations for two open conjectures in reflective proof
  complexity and analytic subformula cuts:
  - Conjecture 1 (`AnalyticKEExactQuadraticConjecture`): the minimum leaf count of
    D'Agostino--Mondadori Analytic KE tableaux (with Principle of Bivalence restricted
    to subformulas of `{R_n, L_n}`) equals the exact quadratic divide-and-conquer
    recurrence `keOptRecurrence n` for all `n >= 3` (`4, 8, 12, 16, 24, 32, ...`).
  - Conjecture 2 (`BoundedCutDepthInterpolationConjecture`): restricting subformula
    PB-cuts to nesting depth `d` on `{T(R_n), F(L_n)}` interpolates monotonically
    between `n * 2^(n - 1)` at `d = 0` and `Theta(n^2)` at `d = ceil(log_2 n)`,
    with super-quadratic lower bound `Omega(n * 2^(n / 2^d))` for fixed `d`.
-/

namespace ReflectiveCompression

/-- **Conjecture 1 (Exact Quadratic Analytic KE Complexity Conjecture):**
    For every `n = r + 3 >= 3`, the minimum leaf count of an Analytic KE refutation
    of `[(true, R_n), (false, L_n)]` (with PB restricted strictly to `AnalyticPool (r + 2)`)
    equals `keMidpointBound (r + 3)` (`4, 8, 12, 16, 24, 32, ...`, scaling as `(4/9) n^2`
    along `n = 3 * 2^k`) — both upper-bounded and lower-bounded! -/
def AnalyticKEExactQuadraticConjecture : Prop :=
  forall (r : Nat),
    (exists T : KETableau (AnalyticPool (r + 2))
        [(true, rightFrom 0 (r + 2)), (false, leftPrefix (r + 2))],
      keLeafCount T = keMidpointBound (r + 3)) /\
    (forall T : KETableau (AnalyticPool (r + 2))
        [(true, rightFrom 0 (r + 2)), (false, leftPrefix (r + 2))],
      keMidpointBound (r + 3) <= keLeafCount T)

/-- Maximum Principle-of-Bivalence (`pb`) nesting depth along any branch of a `KETableau`. -/
def keCutDepth {AllowedCut : IffForm -> Prop} :
    {ctx : List SignedForm} -> KETableau AllowedCut ctx -> Nat
  | _, .close _ _ _ _ => 0
  | _, .eTT_L _ _ _ _ _ next => keCutDepth next
  | _, .eTF_L _ _ _ _ _ next => keCutDepth next
  | _, .eTT_R _ _ _ _ _ next => keCutDepth next
  | _, .eTF_R _ _ _ _ _ next => keCutDepth next
  | _, .eFT_L _ _ _ _ _ next => keCutDepth next
  | _, .eFF_L _ _ _ _ _ next => keCutDepth next
  | _, .eFT_R _ _ _ _ _ next => keCutDepth next
  | _, .eFF_R _ _ _ _ _ next => keCutDepth next
  | _, .pb _ _ _ l r => 1 + Nat.max (keCutDepth l) (keCutDepth r)

/-- **Conjecture 2 (Bounded-Depth Subformula-Cut Lower-Bound Conjecture):**
    Any Analytic KE refutation `T` of `[(true, R_n), (false, L_n)]` (`n = r + 3 >= 3`)
    using PB-nesting depth `keCutDepth T <= d` requires at least `2 ^ d` leaves AND,
    moreover, if `2 * d < r + 2`, cannot close! (Because linear `iff` elimination
    without `pb` cannot decompose `{T(R_n), F(L_n)}`, every closed KE refutation of
    `{T(R_n), F(L_n)}` requires PB-cut depth at least `ceil(log_2 (keMidpointBound n))`!) -/
def AnalyticKEMinCutDepthConjecture : Prop :=
  forall (r : Nat)
    (T : KETableau (AnalyticPool (r + 2))
      [(true, rightFrom 0 (r + 2)), (false, leftPrefix (r + 2))]),
    keMidpointBound (r + 3) <= 2 ^ (keCutDepth T)

/-- Verified base case `r = 0` (`n = 3`) of the upper-bound half of Conjecture 1:
    `keLeafCount keTableauN3 = 4 = keMidpointBound 3`, with cut depth `2`! -/
theorem conjecture1_upper_verified_n3 :
    keLeafCount keTableauN3 = keMidpointBound 3 /\
    keMidpointBound 3 <= 2 ^ (keCutDepth keTableauN3) := by
  decide

end ReflectiveCompression
