"""Reproduce the finite examples for Peak.block_threshold with ordinary BFS."""

from collections import deque
from math import gcd


def reachable(start: int, cap: int, scale: int = 1) -> bytearray:
    """With a scale, keep only moves that also work after multiplication."""
    seen = bytearray(cap + 1)
    seen[start] = 1
    queue = deque([start])
    while queue:
        x = queue.popleft()
        y = 2 * x
        if y <= cap and not seen[y]:
            seen[y] = 1
            queue.append(y)
        y = int(str(x)[::-1])
        if y <= cap and not seen[y] and (scale == 1 or int(str(x * scale)[::-1]) == y * scale):
            seen[y] = 1
            queue.append(y)
    return seen


def check_digits(seen: bytearray, k: int) -> None:
    exceptions = {(3, 7), (5, 9), (6, 7), (7, 9)}
    for j in range(1, k):
        for a in range(1, 10):
            for b in range(1, 10):
                m = a * 10**j + b
                if gcd(m, 33) != 1:
                    continue
                if a == b:
                    expected = 2 * j < k
                else:
                    expected = (min(a, b), max(a, b)) not in exceptions or j + 1 < k
                assert seen[m] == expected, (k, m)


def main():
    for k, cap in [(2, 1250), (4, 120310), (6, 12000410)]:
        base = 10**k
        p = base + 1
        exact = reachable(1, cap)[:base]
        # Check the alternative proof via the suffix after the last critical doubling.
        assert exact == reachable(cap, cap, p)[:base]
        if k == 2:
            # At this width we can also search the original graph directly.
            assert exact == reachable(1, cap * p)[::p][:base]
            assert not any(reachable(1, cap * p - 1)[::p][:base])
        if k == 6:
            check_digits(exact, k)
            assert exact[101] and not exact[10001]
        assert all(gcd(m, 33) == 1 for m, yes in enumerate(exact) if yes)
        print(f'k={k}  exact={sum(exact)}  positive blocks={base-1}  '
              f'coprime to 33={sum(gcd(m, 33) == 1 for m in range(1, base))}')


if __name__ == '__main__':
    main()
