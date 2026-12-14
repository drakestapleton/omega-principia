# Start with a hot object

A hot piece of metal glows red. Heat it further and more of the light shifts toward shorter wavelengths. The puzzle around 1900 was to predict how much radiation a hot object emits at each frequency.

## 1 · Where infinity entered the story

Division asks a multiplication question. If 6 divided by 3 equals 2, that is because 3 times 2 equals 6. A value for 1 divided by 0 would have to satisfy 0 times that value equals 1. No ordinary number does. For 0 divided by 0, every ordinary number passes the multiplication test, so it picks no unique answer.

[One Riemann exercise](om34/five/README.md) allows a denominator of zero. Try values closer and closer to the endpoint. The value assigned by a convention at a point can tell you very little about what happens nearby.

The radiation problem comes from **adding too much**. In a cavity there are more and more ways for high-frequency waves to fit. Giving each wave mode the same average thermal energy makes the predicted energy per frequency grow like frequency squared. Extending the calculation to higher and higher frequencies sends the total to infinity. Every frequency used in that argument can be strictly positive.

Planck’s 1900 model used energy elements proportional to frequency. In the modern interpretation, a high-frequency photon costs more energy, so at a given temperature very few are present. The high-frequency tail dies away. The classical divergence is the later textbook formulation known as the ultraviolet catastrophe. It illustrates one of the reasons quantum physics was needed. See the [Berkeley radiation calculation](https://bohr.physics.berkeley.edu/classes/221/notes/quantemf.pdf#page=13).

At zero frequency the quantum expression below has a familiar-looking zero over zero. A limit explains it. For $u>0$ we have $e^u-1\ge u$, so $0\le u^3/(e^u-1)\le u^2$. As $u$ approaches zero the upper bound shrinks to zero. The classical total grows as $B^3/3$ when the upper cutoff $B$ grows. The problem lies at the high end.

Try [the exact sampled shapes](evidence/shapes.tsv). Measure frequency by the dimensionless variable $u=hν/(k_B T)$, choose $u=j\log 2$, and scale each curve to 1 at $j=1$. At $j=10$ the classical curve is $100$, while the quantum curve is $1000/1023$. At $j=40$ they give $1600$ and $64000/1099511627775$. Each row contains $j$, the classical value, and the numerator and denominator of the quantum value. These are samples of the shape. The total energy requires an integral.

## 2 · How prime numbers enter a heat calculation

After the physical constants and temperature scaling have been taken out, the total is

$$
I=\int_0^\infty \frac{u^3}{e^u-1}\,du.
$$

For every positive $u$, the fraction $1/(e^u-1)$ is the geometric series $e^{-u}+e^{-2u}+e^{-3u}+\cdots$. Multiplying by $u^3$ and integrating the $n$th term gives $6/n^4$. These terms are positive and the series of integrals converges. Positivity permits the exchange of sum and integral by monotone convergence.

$$
I=6\left(1+\frac1{2^4}+\frac1{3^4}+\frac1{4^4}+\cdots\right)
 =6\zeta(4)=\frac{\pi^4}{15}.
$$

Why should primes appear? Write 12 as $2^2\times3$. Every positive integer has its own unique list of prime powers. Choose one power from each factor in the product below. Exactly one choice produces $1/12^4$, and the same reasoning works for every other term.

$$
\zeta(4)=\prod_{p\,\mathrm{prime}}(1-p^{-4})^{-1}.
$$

[Omega adds the terms and multiplies the prime factors](evidence/heat.tsv). Through 8192, both calculations place the answer near **6.49393940227**. The file gives integer lower and upper bounds in units of $10^{-18}$. Removing 2 from the product makes the intervals [disjoint at the first check](evidence/missing-two.tsv). That failure matters. Two implementations that always agree even when one is damaged teach us little.

## 3 · What Riemann asked

Replace the 4 by a variable $s$. When its real part exceeds 1, the convergent sum and prime product still describe the same function. A complex input has two coordinates, written $s=σ+it$. In a term $n^{-s}$, $σ$ controls the size and $t$ controls a rotation by $-t\log n$.

Mathematicians extend the function beyond the region where that original sum converges. This is analytic continuation. At $s=1$ the zeta function has a pole. A **zero** is an input where the extended function equals zero. This is different from dividing by zero.

There are familiar zeros at $-2,-4,-6,\ldots$. The Riemann hypothesis says that **every other zero has first coordinate exactly 1/2**. The importance for primes comes from explicit formulas for weighted prime counts. A zero at $σ+it$ contributes an oscillating term with a scale involving $x^σ$. Pushing a zero to the right of one half would allow a larger fluctuation. Square-root scale here allows logarithmic factors and concerns aggregate counts. It does not give the next prime on demand.

[Take the next step with Omega](sm121/thermal/README.md). A modified thermal curve gives a convergent integral on the line through one half. Two of its dips agree to nine decimals with separately calculated heights. The linked host replay runs on the CPU and carries `verdict=NOT_RUN` for hardware.

The heat calculation uses a value at 4. It works without knowing where the zeros are. For the proof history and human explanations see [Rubinstein’s account of the argument by Alpöge and Claude and Sernau edition](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/). [Sutherland’s report on OpenAI’s extended proof](https://math.mit.edu/~drew/erh/index.html) distinguishes replay of the formal statements from the task of comparing their meaning to an informal claim. This package follows a finite part of the Sernau edition. It does not replay either entire proof.

### Listen for a prime power

Imagine a staircase that goes up only when a number is a prime or a power of one prime. At 8 it rises by $\log 2$ because $8=2^3$. At 9 it rises by $\log 3$. At 10 it stays flat because $10=2\cdot5$. The heights of the zeta zeros supply frequencies for a formula that describes that staircase.

Omega used 16,384 of those frequencies to estimate how far the staircase rises at each integer. The estimate from averaging several cutoffs separated every rise from every flat step through 2,048. It first called a flat step a rise at 2,541. [Follow the computation](WAVES.md) to see where the frequencies come from and why a single threshold fails farther out. Searching along the halfway line assumes the location we are exploring. It cannot check for zeros elsewhere.

## 4 · Why change a measurement?

Symmetry across a line allows two points on opposite sides. It cannot force either point to lie on the line. One proof strategy rules out every point to the right of the line first. Symmetry then does the rest.

Here is the idea behind the [one-sided criterion](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=8).

1. Suppose a zero lies to the right of one half. Put a line at $β$ strictly between them.
2. Measure a weighted prime sum with an additional sign test, called a quadratic twist. In a transform of its remainder, the signal of a zero involves a difference of multiplicities. A matching twisted zero could hide it.
3. The proof constructs a twist avoiding twisted zeros in the relevant region, so the original zero would have a detectable contribution there.
4. A separate [upper bound on the remainder](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=41), combined with a positivity argument using Landau’s theorem, forces that contribution to vanish. A genuine zero would have positive multiplicity. That contradiction excludes it.

Where does one half enter this estimate? One [construction](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=41) uses a power of two $m$ between $\sqrt x$ and $2\sqrt x$ for the number of lifts. An [inequality](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=40) has a term with a factor $1/m$. The work of the proof includes controlling everything else so the whole upper bound eventually beats $x^{β-1}$ for each $β>1/2$. The little [scale table](evidence/scales.tsv) illustrates only the rounding of $m$. Choosing $m$ alone proves no zero exclusion.

Try the finite experiment. Mark a number depending on whether it can be a square modulo each of seven primes. Count how often each test marks a member of a pair.

| Pair | First two marks on the members | Marked by test 1 | Marked by test 2 | Marked by both |
| --- | --- | ---: | ---: | ---: |
| 21677041 and 19551841 | 00 and 11 | 1 | 1 | 1 |
| 1275121 and 5082001 | 10 and 01 | 1 | 1 | 0 |

The five other marks are all zero. The separate counts conceal a difference the joint count sees. What if the question changes? The actual prime sum weights each prime power $n=p^e$ by $\log p\,(1/n-1/x)$ before applying the filter. Now even the first test distinguishes the pairs. Its marked members have weights in [415079, 415080] and [10653811, 10653812] trillionths respectively, before doubling. See the [calculated enclosures](evidence/weights.tsv). The proof’s actual twist selection and its asymptotic bound go well beyond this finite check.

## 5 · How much information is in one number?

Give each alternative a nonnegative weight $w_i$ with positive total. Normalize to probabilities $p_i=w_i/\sum w_i$. The chance that two independent samples agree is $\sum p_i^2$. Its reciprocal is the effective number of alternatives.

$$
N_{\mathrm{eff}}=\frac{1}{\sum_i p_i^2}
=\frac{(\sum_i w_i)^2}{\sum_i w_i^2}.
$$

If four alternatives are equally likely, the effective number is four. If one gets all the probability, it is one. A noninteger value is ordinary. For weights $1/n^2$, this gives $\zeta(2)^2/\zeta(4)=5/2$. The very same $\zeta(4)$ from thermal radiation appears in the denominator.

- **Transfer matrices.** When an even-time partition function is represented by a finite sum of eigenvalue powers, set $w_i=λ_i^t$. The ratio is $Z(t)^2/Z(2t)$. Subtract one and you have the form of the partition excess considered in the lattice work. The two boxes on the [first page](README.md) have this same ratio at $t=1$ with different ratios of second-largest to largest weight, $5/6$ and $3/7$. A scalar can lose information about decay. This example uses positive finite lists. A proof of the [continuum Yang-Mills problem](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) must account for the field theory and the limit.
- **Model outputs.** A softmax makes probabilities from exponential weights. Condition on two tokens at temperature one. Exchanging the two scores leaves the effective number unchanged while reversing which token is favored. Keep the signed score difference if the winner matters. A readout describes a model at one point. Training also needs the target, the loss and the way changing each weight changes that loss.

[Run the switches](README.md) to see how another measurement can disambiguate a hidden effect, and how to recognize when the assumption that allowed that recovery has failed.

**The common rule is to specify the measurement and its limits.** A shared identity lets a method travel between problems. Each problem still needs its own evidence that the assumptions apply.
