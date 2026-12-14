# A search from a thermal curve

14 December 2026. The heights are already known from previous work. The new search receives no prime table, zeta ordinates or heights as inputs. This is a numerical consistency test, not an independent discovery of the zeros. Fix the procedure before evaluating the grid.

For $B(x)=x^3/(e^x-1)$, form $[B(x)-B(2x)/4]/x^3=1/(1+e^x)$. Multiply by $x^{s-1}$ and integrate on the positive ray. [NIST 25.5.3](https://dlmf.nist.gov/25.5.E3) gives $(1-2^{1-s})\Gamma(s)\zeta(s)$ for real part positive. On the line $s=1/2+it$ neither factor multiplying zeta is zero. Apply [NIST 5.4.4](https://dlmf.nist.gov/5.4.E4) for the gamma magnitude.

Work in $u=\log x$. To keep high-frequency cancellation within binary64 resolution use the ray at angle 1.375 radians, below the nearest poles at the imaginary axis. Use midpoints in $[-88,8]$, in 128 consecutive blocks of 64 points each. Compute the real and imaginary components of each block in Omega, including the fixed angle phase. Leave the common exponential attenuation outside. Round each component to an integer in units of $10^{-15}$ and split it into three signed base-1,000,000 digits. For each batch of 24 frequencies this gives 144 columns and 128 blocks. Use the fixed SM121 matrix. Its first row performs each complete sum. Require every signed control row and digit plane to agree with the independent integer transform. Only after summing, restore the magnitude correction to obtain a numerical estimate of $|\zeta(1/2+it)|$.

1. Sweep integer frequencies 1 through 24. Keep the two lowest strict interior local minima, sorted by frequency.
2. For each minimum use twelve candidate points covering ±0.55 of the previous spacing. The new spacing is one tenth of the last one. Use ten refinements. A minimum at either edge or a tie at the minimum in refinement invalidates that search. Keep integer frequency ticks of $10^{-11}$.
3. Test each returned location, plus eleven other offsets on a grid of 0.05, with a second ray of 1.4375 radians and twice as many points. Require that the smallest reading is at the center and smaller than $10^{-8}$. Demand signals above 0.001 at both neighboring frequencies. Report failures. Compare both locations, rounded to nine places, with the earlier nonthermal results only after the last choice.
4. Tamper with a state and a summed column. Both corruptions must be rejected. Report any amendment in a separate note. Each batch must be reconstructed from the preceding answers on that path. Keep dry and live data separate. No parameter will be adjusted using the difference from a catalog height.

These conditions test a finite grid and two candidate minima. They cannot certify a root or exclude other zeros. The complex contour is a way to compute a mathematical transform. This is no claim that a radiometer can resolve its small physical signal.

---

**Archive note added after the search.** The 2,880 bytes above this note are the unchanged plan, including its final newline. The Makefile checks that prefix against the original dated digest in [thermal-plan.pin](thermal-plan.pin). This plan records no device result and carries `verdict=NOT_RUN` for SM121 hardware.
