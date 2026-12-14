# Five steps from the Riemann exercises

What happens if you substitute $x=1$ into $1/[x(1-x)]$? This is an actual edge case in the third question. It helps explain **exactly what a proof has to say about its operations**.

These are new native Omega solutions to the mathematical parts of H-REC-01 through H-REC-05 in the Principia archive. The questions are the first five rows of `experiments/omega_riemann_explainer/dataset/heldout_eval.jsonl` (SHA-256 `0eb5636e878601d8a4b2354e9afffc27dc57cd1db325b59964eb9ad4b1fe2898`). They are short exercises selected from a much longer argument. The [lesson](../../LESSON.md) explains why it matters for prime numbers and where the main analytic work lies.

## Start with 03 · What a zero denominator can mean

The question asks whether
$$
\frac{n/\phi}{x(1-x)}\ \ge 0
\qquad(n,\phi\in\mathbb N,\quad 0<x\le1).
$$

On $0<x<1$ with $\phi>0$, both divisors are positive. The expression is nonnegative. The written conditions also permit $x=1$ or $\phi=0$.

* Ordinary division requires a unique solution of $bq=a$. At $b=0$ there is none for $a\ne0$, and every $q$ works for $a=0$. A real-valued inequality needs extra hypotheses at these inputs.
* A system can define an operation everywhere by choosing $a/0=0$. The inequality then holds at the boundary too. In that system one must prove $b\ne0$ before using the cancellation rule $b(a/b)=a$.

Try $n=\phi=1$ and $x=1-1/k$ for integers $k\ge2$. The quotient is $k^2/(k-1)=k+k/(k-1)>k$. It grows beyond every fixed bound. Assigning a value at the endpoint has no effect on that growth.

| $x$ | Strict value | With the zero convention |
| --- | ---: | ---: |
| $1/2$ | $4$ | $4$ |
| $9/10$ | $100/9$ | $100/9$ |
| $99/100$ | $10000/99$ | $10000/99$ |
| $1$ | undefined | $0$ |

The [native proof](Five.evp) distinguishes a missing answer from a fraction with positive denominator. `Ratio.agree` handles nonzero natural denominators. `Ratio.noPositiveQuotient` and `Ratio.everyQuotientFitsZero` prove both multiplication tests for naturals. `Ratio.sign` gives the general implication from the product and division sign laws. It takes those laws as parameters, including the zero case for total division. Interpret the sign predicate as nonnegativity and the fourth input as $1-x$.

The [calculator](endpoint.om) uses exact integers. For $x=a/(a+d)$ it forms $n(a+d)^2$ and $\phi ad$ without cancelling any zero. [The table](endpoint.tsv) stores those integers, a strict-defined flag and the reduced fraction under the zero convention. A fraction in the proof stores the predecessor of its denominator, so the constructor with arguments 0 and 0 represents $0/1$. The table prints the actual denominator.

Compare this with the [thermal curve](../../sm121/thermal/README.md). Its apparent $0/0$ at the origin has a finite limiting value after simplification. That is a different question from the high-frequency divergence of the classical radiation integral.

## 01 · Why the halfway line

Write a zero as $s=\sigma+it$. Its reflection $1-s$ has first coordinate $1-\sigma$. If both are regular zeros and there is no regular zero to the right of one half, then

$$
\sigma\le\tfrac12,\qquad 1-\sigma\le\tfrac12.
$$

The second inequality says $\sigma\ge\tfrac12$. Together they force equality. Without the right-hand exclusion, symmetry alone allows a pair at $0.4$ and $0.6$.

`Line.finish` uses the order laws, the reflected bound, two regularity proofs, two zero witnesses and the exclusion. In the application, $s\ne1$ and $s\ne0$ keep both evaluations away from the pole. Specializing a nonvanishing theorem for a family of L-functions to zeta, proving that theorem and proving the functional equation are outside this certificate. The [proof outline](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=41) describes the separate estimates.

## 02 · A common divisor must be one

For any positive integer $q$, put $y=4620q-1$, $a=2y+1=9240q-1$ and $b=4(y+1)=18480q$. Then

$$
a^2=(2y+1)^2=4y(y+1)+1=by+1.
$$

Any common divisor divides both $a^2$ and $by$. They are consecutive integers. The only possibility is 1. The [terms](Five.evp) prove this by induction and cancellation on natural numbers. `Lift.progression` lets the coefficient and $q$ be arbitrary successors. Set $m=4619$ and $t=q-1$. For a separate executable check, the calculator also tests the substitution, identity and Euclidean gcd for $q=1$ through $100000$.

## 04 · One coordinate is insufficient

If the real part of $c$ is both at most and at least zero, antisymmetry gives $\operatorname{Re} c=0$. The point $i$ also satisfies those bounds. The additional premise $\operatorname{Im} c=0$ fixes both coordinates. `Residue.twoSigns` uses the order law and the rule that zero coordinates identify the origin. In the longer proof the hard part is obtaining the sign bounds on a residue.

## 05 · How to use an eventual estimate at every positive input

Suppose $|E(v)|\le C e^v$ for $v\ge0$, $\beta>0$ and $E(v)\le e^{(\beta-1)v}$ for $v\ge Y$. Choose a **single** constant

$$
K=\max(1,|C|e^Y e^Y).
$$

* If $0<v<Y$, then $E(v)e^v\le |C|e^ve^v\le |C|e^Ye^Y\le K\le K e^{\beta v}$. If $Y\le0$ this case is empty.
* If $v\ge Y$ and $v>0$, then $E(v)e^v\le e^{(\beta-1)v}e^v=e^{\beta v}\le K e^{\beta v}$.

`Envelope.witness` supplies the formula for $K$ before introducing the values at a particular index. Substitute $B=|C|$, $U=e^Y$, $w=e^v$, $e=e^{(\beta-1)v}$ and $g=e^{\beta v}$. The exact inputs to the kernel include the order and multiplication laws, the bounds for the maximum, $1\le g$, the growth bound $E\le Bw$, the product identity $ew=g$ and the alternative $w\le U$ or $E\le e$. These are mathematical premises. The certificate checks their consequences. It does not construct the real numbers or prove the underlying analytic estimates.

## What the machine checked

[Five.evp](Five.evp) adds 30 theorems to a shared 24-theorem arithmetic prelude. [The goal list](goals.txt) names every theorem. The independent Evidentia v2 kernel checks all 86 declarations from an empty environment with no declared axioms. The root is `9cd173f01fb48734ad205423532ad9d39fe2a7faf5e1252cebdac55036383103`. It rejects the proposed proofs with [one zero missing](MissingMirror.evp), [one unit lost](LostUnit.evp), [division policies conflated](UndefinedZero.evp), [an imaginary component omitted](MissingImag.evp) and [a reversed bound](MissingScale.evp). Each is encoded first and fails in the kernel with status 76.

The [tier 2 OM-4 record](Five.om4cap) covers the five named implications with those hypotheses. Its [binary representation](Five.om4c) carries the digest of the [proof object](Five.omev2). The [receiver](fiveBind.om) compares both representations, the regenerated object, the ordered goals and the proof source against their SHA-256 digests. It rejects even a kernel-valid object of the same length with a renamed theorem. Schema checks alone do not establish that binding. The binary is used for identity here. The profile's W4 example lowerer is specific to addition.

The [Mac](evidence/Apple.txt) and [Linux ARM64](evidence/Linux.txt) logs include successful runs and deliberately failing cases. Both hosts generated identical proof bytes and rational results. The Linux run also rebuilt the OM-4 capsule from its text. The [OM-3 sums](../README.md) describe cancellation in a separate numerical experiment. For GPU execution the linked experiment records `verdict=NOT_RUN`. These five checks run on CPUs and share the arithmetic prelude with that experiment. Counts from different certificates overlap.

## Replay

Use the absolute paths and installed native tools in the [parent instructions](../README.md#replay). From this directory run `make -s check` for the complete check or `make -s certify` for the proof and five rejection cases. Both use fresh output directories. The full check prints the new executable path ending in `/endpoint`. Pass it four arguments $n,\phi,a,d$ in that order, each a natural up to 100000 written in one to six decimal digits, with $a>0$. It returns status 65 and prints both policies for a zero divisor, 2 for malformed or out-of-range input, and 0 for ordinary division. The arithmetic uses unsigned 64-bit words within those bounds.

Drake Stapleton requested this investigation and the native verification. OpenAI Codex wrote the proof terms, examples, receiver, tests and explanation using the project's Omega tools.
