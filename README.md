# False discovery and false nondiscovery under one Gaussian factor

[Single-column PDF](reading-edition/main.pdf) · [LaTeX source](reading-edition/main.tex)

[Lean proofs](lean/) · [Scope and assumptions](lean/SCOPE.md) · [Axiom checks for 58 declarations](lean/VERIFICATION.md) · [Replay instructions](lean/REPLAY.md)

Samuil Petkov · Department of Physics, École normale supérieure, Université PSL

[Hexagon 2611.00659v1](https://hexagonmath.org/2611.00659v1) · [PDF](https://hexagonmath.org/pdf/2611.00659v1) · [LaTeX source](paper/main.tex)

A common Gaussian factor correlates the test statistics. A procedure that sees all coordinates can estimate the common shift. In the fixed-parameter, large-sample limit the paper identifies the optimal FDR–FNR trade-off with the lower convex envelope of the independent Gaussian threshold curve at effective signal $\mu/\sqrt{1-\rho}$. Procedures that see only their own coordinate and a shared independent random seed can face a strictly worse trade-off.

<!-- mathematical-illustration -->
## If every score jumps by one point, which discoveries should change?

Imagine screening 52 samples with an instrument whose baseline drifts. A high reading could mean a real signal or a shift in the whole batch. A fixed cutoff can flag noise one day and miss signals the next. If you know the expected batch mean, the observed average tells you how far the baseline may have moved.

What fraction of flagged samples are noise, and what fraction of unflagged ones hide a signal? In the one-factor Gaussian model with fixed parameters, Petkov proves that as the batch grows, the best trade-off between these two expected fractions matches what we could achieve if we knew the shift. Deciding from each score alone can do strictly worse, even with a shared random seed.

![A fixed cutoff flags more noise as 52 scores drift upward, while a cutoff that moves with the batch mean keeps the same two false flags and one miss.](docs/intuition/motion.gif)

This simulation holds one batch fixed at the paper’s example parameters and counts individual mistakes as only the shared shift varies.

[Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## A supporting line below both endpoints

The paper's Gaussian witness takes $\pi_1=1/4$, $\mu=2$, $\rho=1/2$ and weight $\kappa=2/5$. At the midpoint threshold $t=\sqrt{2}$, let $\eta$ be the standard normal upper tail there. The false discovery and false nondiscovery ratios are

$$q = \frac{3\eta}{1+2\eta}, \qquad r = \frac{\eta}{3-2\eta}.$$

Mills' inequality gives $\eta \lt 1/(2e\sqrt{\pi}) \lt 1/9$. Keeping the denominator in the first ratio gives $q \lt 3/11$. Hence the minimum weighted cost $H$ satisfies

$$H \le r + \tfrac25 q \lt \frac{41}{275} \lt \frac{13}{75}.$$

The final fraction is the paper's stated bound. The smaller endpoint cost is $1/4$. Its distance above $H$ exceeds $111/1100$. This comparison concerns the supporting line. It does **not** give that number as a lower bound for the difference between the two procedures' FNRs at a fixed FDR.

## Reproduce the arithmetic

Use Python 3.10 or later with its standard library.

~~~sh
python -B check_witness.py
~~~

[The checker](check_witness.py) evaluates rational lower bounds for $e$ and $\pi$, verifies the last step of the Mills estimate and checks both fractions and the endpoint margin. It takes the analytical tail inequality and the formulas for the threshold curve as inputs. The limiting frontier and separable-gap theorems are proved in the paper.

## Source and attribution

The [paper directory](paper/) reproduces the published Hexagon source unchanged under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Cite Samuil Petkov and the version linked above. Files outside that directory are separate companion materials and carry no additional license grant.
