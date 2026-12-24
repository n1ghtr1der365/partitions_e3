"""
Elementary bounds for Ballantine-Beck-Merca Conjecture 1(ii) (arXiv:2408.13346):
    o_3(n) >= d_3(n) for all n >= 21.

Lower bound: o_3(n) >= 1 + D(n - 2) (via injectivity of pre_3 on O_{>=2 ones}(n)).
Upper bound: d_3(n) <= 1 + p_3(n) + R_S(n) for n >= 40, where R_S(n) counts
distinct-part partitions whose intersection with S = {1,2,3,4,5,6,8,9,10,12}
contains no 4-tuple {a,b,c,d} with a*b = c*d.
"""
from itertools import combinations


def has_equal_pair_product(subset):
    seen = {}
    for a, b in combinations(subset, 2):
        p = a * b
        if p in seen:
            for c, d in seen[p]:
                if len({a, b, c, d}) == 4:
                    return True
            seen[p].append((a, b))
        else:
            seen[p] = [(a, b)]
    return False


def main(N=200):
    S = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12]
    max_sum = sum(S)
    P_S = [0] * (max_sum + 1)
    good = 0
    for mask in range(1 << len(S)):
        A = [S[i] for i in range(len(S)) if (mask >> i) & 1]
        if not has_equal_pair_product(A):
            P_S[sum(A)] += 1
            good += 1

    D = [0] * (N + 1)
    D[0] = 1
    for m in range(1, N + 1):
        for s in range(N, m - 1, -1):
            D[s] += D[s - m]

    G = [0] * (N + 1)
    G[0] = 1
    S_set = set(S)
    for m in range(1, N + 1):
        if m in S_set:
            continue
        for s in range(N, m - 1, -1):
            G[s] += G[s - m]

    R = [0] * (N + 1)
    for i, a in enumerate(P_S):
        if not a:
            continue
        for j in range(N + 1 - i):
            R[i + j] += a * G[j]

    p3 = [0] * (N + 1)
    for a in range(1, N):
        for b in range(a, N):
            if a + b >= N:
                break
            for c in range(b, N - a - b + 1):
                if a + b + c <= N:
                    p3[a + b + c] += 1

    last_bad = -1
    for n in range(40, N + 1):
        if D[n - 2] < p3[n] + R[n]:
            last_bad = n

    print(f"S = {S}: {good}/{1 << len(S)} good subsets ({good / (1 << len(S)):.4f})")
    print(f"D(n - 2) >= p_3(n) + R_S(n) holds for all {last_bad + 1} <= n <= {N}")
    for n in [70, 80, 85, 90, 100, 150, 200]:
        if n <= N:
            print(
                f"  n={n:3d}: D(n-2)={D[n-2]:10d}, p3+R_S={p3[n]+R[n]:10d}, "
                f"margin={D[n-2] - p3[n] - R[n]:+10d}"
            )


if __name__ == "__main__":
    main()
