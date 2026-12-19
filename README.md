# Exact peak heights for doubling and decimal reversal

Start at 1. A move doubles the current integer or reverses its ordinary decimal
digits, so reversing 120 gives 21. For a target n, let H(n) be the smallest
possible maximum integer visited on a finite path from 1 to n, counting both
endpoints. Set H(n) to infinity when n is unreachable.

## The single block

For every even integer k ≥ 6,

$$H(10^k+1)=(12\cdot 10^k+410)(10^k+1).$$

The three smaller even exponents give H(2) = 2, H(101) = 126250 and
H(10001) = 1203220310. Odd exponents give unreachable targets.

For example, every path to 1000001 must visit an integer at least
**12000422000410**. A path exists with precisely that peak. Even for a
target with only seven digits, a search capped at thirteen digits must fail.

[Peak.minimum_peak](Challenge.lean) quantifies over every natural exponent k
and every cap M. It states that a path whose values are all at most M exists
if and only if k is even and M meets the threshold above. Path lengths are
unrestricted. The [solution](Solution.lean) proves that exact claim.

The [original Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000052&version=1)
covers this single-block result. The present version extends it to arbitrary repeated blocks.

## When does repeating a block preserve the peak?

Let k be positive, B = 10^k, P = B+1 and 1 ≤ m < B. Multiplying m by P
writes two copies of m, each padded to k places, with initial zeroes dropped.
If k is odd, every target mP is divisible by 11 and unreachable.

For even k, let C = 1250 for k = 2, C = 120310 for k = 4, and C = 12B+410
for k ≥ 6. [Peak.block_threshold](Solution.lean) proves

$$H(mP)\ge H(P)=CP,\qquad H(mP)=CP\iff H(m)\le C.$$

This reduces the equality question to an ordinary search from 1 capped at C.
The number of possible vertices falls from about 12 B² to about 12 B.
When the search fails, the theorem gives a strict lower bound. It does not
in general determine the new peak or whether the target is reachable.

For any fixed m, [Peak.eventual_peak](Solution.lean) proves that m is reachable
if and only if equality holds for all sufficiently large even widths. Indeed,
any finite path to m has a finite maximum. Conversely, even one equality with
m < B and k positive and even yields a path to m by the criterion above.

### An exact counterexample

At k = 6 take m = 10001, so P = 1000001. Both m and mP are reachable.
The smaller search fails because H(10001) = 1203220310 exceeds C = 12000410.
[Peak.counterexample](Solution.lean) gives the exact answer

$$H(10\,001\,010\,001)=16\,104\,974\,776\,610 > H(1\,000\,001)=12\,000\,422\,000\,410.$$

[Nested](Peak/Nested.lean) shows that m = 10^(k−2)+1 fails the equality
test at every even k ≥ 6. At width six, [NestedSix](Peak/NestedSix.lean)
certifies a path of 132 moves attaining this value and rules out any lower cap.
Divisibility by 10001
after projection leaves only 21 possible last doublings below the answer.
A set of 87 vertices excludes some prefixes. A second set of 104 vertices
excludes the remaining suffixes, using the fact that their vertices stay
divisible by 1000001.

### Two nonzero digits

Take even k ≥ 6 and m = a·10^j+b or b·10^j+a with 1 ≤ a ≤ b ≤ 9 and
1 ≤ j < k. Assume m is coprime to 33. Equivalently, 3 does not divide a+b,
j is odd if a+b = 11, and j is even if a = b.
[Peak.two_digit_threshold](Solution.lean) gives a [direct test](Peak/TwoDigits.lean).

* For equal digits, equality holds exactly when 2j < k.
* For the pairs (3,7), (5,9), (6,7), (7,9), equality holds exactly when j+1 < k.
* For every other admissible pair, equality always holds.

For example, the fixed multiplier 10001 first attains the single-block peak
at even width 10. The formal proof uses [paths for distinct digits](Peak/Pairs.lean)
and [closed sets of predecessors](Peak/PairBlocks.lean).

### Finite checks

The optional script [tools/blocks.py](tools/blocks.py) computes the same set
in two ways, by searching from 1 to m and by projecting the final part of a
path to mP. For k = 2 it also checks the full graph at CP and CP−1.
These counts come from Python. The general theorems use no computed counts.

| Width k | Positive blocks | Coprime to 33 | Attain H(P) |
| ---: | ---: | ---: | ---: |
| 2 | 99 | 60 | 46 |
| 4 | 9999 | 6060 | 5268 |
| 6 | 999999 | 606060 | 531203 |

## Why this family requires large intermediate values

Write B = 10^k and P = B+1. Multiplying a short integer by P repeats a decimal
block. Reversal commutes with this multiplication while the two copies are
disjoint or overlap without carrying. This makes the repeated blocks hard to
enter. The proof exploits the carry that finally permits entry.

* **Necessity.** [Barrier](Peak/Barrier.lean) follows paths backwards. A path
  to P for positive k staying below 20 B² has a doubling x → 2x with x ≥ 6 B²,
  x ending in 5 and P dividing x. For even k ≥ 6, a peak below the claimed
  minimum leaves just 21 possible values of x. [Cuts](Peak/Cuts.lean) rules
  out a prefix reaching x or a suffix from 2x to P for each candidate.
  [Tables](Peak/Tables.lean) provides the checked sets, using one parametric
  table for k ≥ 8, along with separate small cases.
* **Attainment.** [Upper](Peak/Upper.lean) builds paths for all even k ≥ 18.
  A fixed sequence of moves adds two zeroes in each of two gaps in an auxiliary
  number, increasing k by two. A second sequence reaches (6B+205)P. Doubling
  attains the claimed peak. Reversing it gives (14·10^(k−1)+21)P. Keeping P
  fixed, another sequence reduces the exponent in the multiplier by eight at
  a time. Four endings finish the path. Explicit paths cover the smaller
  positive even cases.
* **Unbounded parameters.** [Decimal](Peak/Decimal.lean) proves identities for
  blocks separated by arbitrary runs of zeroes or nines via polynomials in
  10^t−1. [Routes](Peak/Routes.lean) proves that checked move sequences give
  bounded paths. [Paths](Peak/Paths.lean) contains the witnesses. The Lean
  kernel checks these data for the whole family.
* **Classification.** [Exact](Peak/Exact.lean) combines the bounds and handles
  odd k by divisibility by 11, which both operations preserve in both directions.

## Why the block criterion works

* **Projection.** The same lower bound applies to each mP with m < B.
  Under the cap CP, the last critical doubling must land at CP.
  [Projection](Peak/Projection.lean) proves that every later vertex is
  divisible by P and division gives legal moves from C to m. For k ≥ 6,
  [Transfer](Peak/Transfer.lean) constructs paths from 1 to C under cap C.
  [SmallSeeds](Peak/SmallSeeds.lean) deals with the two smaller widths.
  In particular 1250 itself is unreachable under cap 1250, but starting
  there adds no new targets below 100.
* **Lifting.** [Lift](Peak/Lift.lean) follows a path from 1 to m at cap C.
  Multiplying by P respects doubling, but carries can spoil reversal. The
  induction only requires a scaled path at vertices where reversal behaves
  well or a trailing zero permits padding. At the critical doubling, the
  known path to CP replaces the prefix. [PlainCuts](Peak/PlainCuts.lean)
  and [SmallCuts](Peak/SmallCuts.lean) exclude earlier exceptions by checking
  closed sets on the original, smaller graph.

## How to verify

Use the Lean version in [lean-toolchain](lean-toolchain). The project uses the
standard library and has no external package dependencies.

```sh
lake build
lake comparator --config comparator.json
```

The standard Comparator command requires Linux with working Bubblewrap.
The standalone Challenge has one deliberate `sorry` per statement for Comparator.
Solution imports only the proof development.
It has no proof gaps and uses only the three standard axioms. The generated
certificates are included as Lean source. Verification requires no external
data, search programs or Python. To reproduce the finite counts separately,
run `python3 -B tools/blocks.py` from the project root.

## Scope, earlier work and attribution

[OEIS A385194](https://oeis.org/A385194) studies the least number of moves.
The [2015 Math Stack Exchange discussion](https://math.stackexchange.com/questions/1586134/generating-numbers-by-repeated-doubling-and-digit-reversal)
describes the difficulty of finding paths to 10001 and 1000001.
This project characterizes when a repeated block attains the single-block peak. The general
reachability conjecture remains outside the result.

The [Left to Solve working notes](https://lefttosolve.com/p/oeis-a385194/agent.txt)
credit @ilpoli with a sharp digit-count obstruction for leaving the multiples
of P backwards, including the carry test (11 December 2026), and @wzwzwz9394
with a reported construction for admissible targets a+b·10^d with nonzero
digits a,b (12 December 2026). The latter includes the even exponents here.
Our claim concerns the exact numerical peak on a complete path starting at 1.
Priority is unconfirmed. No external proof code or unproved result from those
notes is used.

The human maintainer directed the project. OpenAI GPT-6.3 Astra agents in
Codex developed the argument, searched for witnesses, wrote the formalization
and prepared the text. Three agent runs reviewed earlier stages. The completed
formalization has not been independently reviewed by a human. See
[formalization.yaml](formalization.yaml) for sources, scope and automation.
