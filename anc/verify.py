#!/usr/bin/env python3
"""Standalone verification suite for:
Reflective Proof Compression and Self-Verification: Exact n 2^(n-1) Analytic Tableau
Separation, Divide-and-Conquer Subformula Cuts, and Stratified Checkers in Lean 4.

Standard library only; raises RuntimeError on any failed mathematical assertion.
"""

from functools import lru_cache


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def make_right(i: int, n: int):
    return ("var", n - 1) if i == n - 1 else ("iff", ("var", i), make_right(i + 1, n))


def make_left(j: int):
    return ("var", 0) if j == 0 else ("iff", make_left(j - 1), ("var", j))


def subformulas(f):
    res = {f}
    if f[0] == "iff":
        res |= subformulas(f[1]) | subformulas(f[2])
    return res


def is_closed(branch) -> bool:
    ts = {f for s, f in branch if s == "T"}
    fs = {f for s, f in branch if s == "F"}
    return len(ts & fs) > 0


def check_exact_smullyan_formula() -> None:
    """Verify Theorem 1: exact minimum Smullyan leaves = 1 (n <= 2) and n * 2^(n-1) (3 <= n <= 8)."""

    @lru_cache(None)
    def min_smullyan_leaves(branch) -> int:
        if is_closed(branch):
            return 1
        best = 10 ** 12
        for item in branch:
            s, f = item
            if f[0] == "iff":
                _, a, b = f
                rem = branch - {item}
                if s == "T":
                    b1 = rem | {("T", a), ("T", b)}
                    b2 = rem | {("F", a), ("F", b)}
                else:
                    b1 = rem | {("T", a), ("F", b)}
                    b2 = rem | {("F", a), ("T", b)}
                val = min_smullyan_leaves(b1) + min_smullyan_leaves(b2)
                if val < best:
                    best = val
        return best

    for n in range(1, 9):
        rn = make_right(0, n)
        ln = make_left(n - 1)
        # Verify compound subformula disjointness for n >= 3
        comp_r = {f for f in subformulas(rn) if f[0] == "iff"}
        comp_l = {f for f in subformulas(ln) if f[0] == "iff"}
        if n >= 3:
            require(len(comp_r & comp_l) == 0, f"Compound overlap at n={n}")
        ans = min_smullyan_leaves(frozenset({("T", rn), ("F", ln)}))
        expected = 1 if n <= 2 else n * (2 ** (n - 1))
        require(ans == expected, f"Smullyan leaf mismatch at n={n}: got {ans} != {expected}")


def ke_midpoint_bound(n: int) -> int:
    if n <= 1:
        return 1
    if n == 2:
        return 2
    if n == 3:
        return 4
    return 2 * (ke_midpoint_bound(n // 2) + ke_midpoint_bound(n - n // 2))


def saturate_ke(branch):
    b = set(branch)
    changed = True
    while changed:
        changed = False
        ts = {f for s, f in b if s == "T"}
        fs = {f for s, f in b if s == "F"}
        if ts & fs:
            return None
        added = set()
        for s, f in b:
            if f[0] == "iff":
                _, x, y = f
                if s == "T":
                    if ("T", x) in b and ("T", y) not in b:
                        added.add(("T", y))
                    if ("F", x) in b and ("F", y) not in b:
                        added.add(("F", y))
                    if ("T", y) in b and ("T", x) not in b:
                        added.add(("T", x))
                    if ("F", y) in b and ("F", x) not in b:
                        added.add(("F", x))
                else:
                    if ("T", x) in b and ("F", y) not in b:
                        added.add(("F", y))
                    if ("F", x) in b and ("T", y) not in b:
                        added.add(("T", y))
                    if ("T", y) in b and ("F", x) not in b:
                        added.add(("F", x))
                    if ("F", y) in b and ("T", x) not in b:
                        added.add(("T", x))
        if added:
            b |= added
            changed = True
    return frozenset(b)


def check_analytic_ke_and_conjectures() -> None:
    """Verify Theorem 2 quadratic law and test Conjectures 1 & 2 exhaustively through n = 6."""
    for r in range(8):
        n_val = 3 * (2 ** r)
        require(
            ke_midpoint_bound(n_val) == 4 ** (r + 1),
            f"(4/9) n^2 scaling failed at r={r}",
        )

    for n in range(1, 7):
        rn = make_right(0, n)
        ln = make_left(n - 1)
        subs = sorted(subformulas(rn) | subformulas(ln), key=str)

        @lru_cache(None)
        def min_ke_stats(branch):
            sat = saturate_ke(branch)
            if sat is None:
                return (1, 0)  # (leaves, cut_depth)
            known = {f for _, f in sat}
            best_leaves = 10 ** 12
            min_depth = 10 ** 12
            for x in subs:
                if x not in known:
                    l1, d1 = min_ke_stats(sat | {("T", x)})
                    l2, d2 = min_ke_stats(sat | {("F", x)})
                    leaves = l1 + l2
                    depth = 1 + max(d1, d2)
                    if leaves < best_leaves:
                        best_leaves = leaves
                    if depth < min_depth:
                        min_depth = depth
            return (best_leaves, min_depth)

        leaves, min_depth = min_ke_stats(frozenset({("T", rn), ("F", ln)}))
        expected = 1 if n <= 2 else ke_midpoint_bound(n)
        require(
            leaves == expected,
            f"Conjecture 1 exact KE match failed at n={n}: got {leaves} != {expected}",
        )
        if n >= 3:
            require(
                expected <= (2 ** min_depth),
                f"Conjecture 2 cut-depth bound failed at n={n}: {expected} > 2^{min_depth}",
            )


def norm_iff(f):
    if f[0] == "var":
        return (False, [f[1]])
    p_a, v_a = norm_iff(f[1])
    p_b, v_b = norm_iff(f[2])
    # Symmetric difference of sorted lists
    sym = sorted(set(v_a) ^ set(v_b))
    return (p_a == p_b, sym)


def check_computational_reflection_and_tower() -> None:
    """Verify Theorem 3 normalizer across n = 1..50 and Theorem 4 stratified tower certificates."""
    for n in range(1, 51):
        rn = make_right(0, n)
        ln = make_left(n - 1)
        nr = norm_iff(rn)
        nl = norm_iff(ln)
        expected = (((n - 1) % 2) == 1, list(range(n)))
        require(nr == expected and nl == expected, f"Normalizer mismatch at n={n}")

    # Verify Stratified Tower consistency certificate structure across levels u = 0..4
    def bot_expr(u: int):
        return ("bot0",) if u == 0 else ("botS", u)

    def tower_check(u: int, expr, cert) -> bool:
        tag = cert[0]
        if u == 0:
            if tag == "axTop0":
                return expr == ("top0",)
            if tag == "axK0":
                _, a, b = cert
                return expr == ("imp0", a, ("imp0", b, a))
            if tag == "axS0":
                _, a, b, d = cert
                return expr == ("imp0", ("imp0", a, ("imp0", b, d)), ("imp0", ("imp0", a, b), ("imp0", a, d)))
            if tag == "mp0":
                _, prem, c_imp, c_prem = cert
                return tower_check(0, ("imp0", prem, expr), c_imp) and tower_check(0, prem, c_prem)
            return False
        else:
            if tag == "liftCert":
                return expr[0] == "lift" and tower_check(u - 1, expr[1], cert[1])
            if tag == "axKS":
                _, a, b = cert
                return expr == ("impS", a, ("impS", b, a))
            if tag == "axSS":
                _, a, b, d = cert
                return expr == ("impS", ("impS", a, ("impS", b, d)), ("impS", ("impS", a, b), ("impS", a, d)))
            if tag == "mpS":
                _, prem, c_imp, c_prem = cert
                return tower_check(u, ("impS", prem, expr), c_imp) and tower_check(u, prem, c_prem)
            if tag == "certQuoteLower":
                _, e_low, c_low = cert
                return expr == ("quoteBox", e_low) and tower_check(u - 1, e_low, c_low)
            if tag == "certReflectLower":
                _, e_low = cert
                return expr == ("impS", ("quoteBox", e_low), ("lift", e_low))
            if tag == "certExFalsoBotLift":
                return expr == ("impS", ("lift", bot_expr(u - 1)), ("botS", u))
            return False

    for u in range(4):
        a_e = ("quoteBox", bot_expr(u))
        b_e = ("lift", bot_expr(u))
        c_e = ("botS", u + 1)
        c1 = ("certExFalsoBotLift",)
        c2 = ("axKS", ("impS", b_e, c_e), a_e)
        c3 = ("mpS", ("impS", b_e, c_e), c2, c1)
        c4 = ("axSS", a_e, b_e, c_e)
        c5 = ("mpS", ("impS", a_e, ("impS", b_e, c_e)), c4, c3)
        c6 = ("certReflectLower", bot_expr(u))
        con_cert = ("mpS", ("impS", a_e, b_e), c5, c6)
        target = ("impS", a_e, c_e)
        require(tower_check(u + 1, target, con_cert), f"Stratified consistency check failed at level {u+1}")


def main() -> None:
    check_exact_smullyan_formula()
    check_analytic_ke_and_conjectures()
    check_computational_reflection_and_tower()
    print(
        "PASS: Reflective Proof Compression verification suite passed all exact n*2^(n-1) "
        "Smullyan tableau, quadratic Analytic KE, computational reflection, and stratified self-verification checks."
    )


if __name__ == "__main__":
    main()
