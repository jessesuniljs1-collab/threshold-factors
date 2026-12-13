## [computer-assisted proof] Reproduction

Run from this directory with assertions enabled. SymPy 1.14.0 was used for the exact part and SciPy 1.16.1 for the exploratory LPs. Use assertions. The archived text logs from Windows PowerShell are UTF-16. The checker reads those logs from the script directory.

~~~powershell
python -B r8d_exact.py 6 7 8
python -B r8d_real.py
python -B r8d_polish.py
python -B r8d_check.py
~~~

[computer-assisted proof] The [exact run](r8d_run.txt) and [replay](r8d_replay.txt) agreed on all output rows. The two mixed cases also passed a subsequent explicit check locating the remaining linear root. The local replay uses the manuscript active sets and saved pole estimates as seeds. The historical exterior replay regenerated and checked exclusion rows with helper modules absent from this package. The proof does not use the higher-order mixture verifier. The degree-7 lower witness was already available in [Ait-Haddou §3.3](https://arxiv.org/pdf/2611.06941). See the proof for calibration, prior work and the failed pure-tail candidates at 9, 13 and 19.

## [numerical] All real poles at 6, 7, 8

[proven] A hypothetical larger radius can be thinned to the tested mean r = B_s, preserving real poles. Parameterize a PGF by

$$
G(w)=\sum_{j=0}^s b_j w^j\prod_{i=1}^s\frac{1-x_i}{1-x_iw},\qquad -1<x_i<1.
$$

Zero parameters allow smaller degree denominators. Numerator coefficients are free in sign. With $Y=\sum x_i/(1-x_i)$ and $V=\sum x_i/(1-x_i)^2$, the constraints are $\sum b_j=1$ and $\sum j b_j=r-Y$. By differentiation the variance minus r is
$$
\sum j^2 b_j+V-r-(r-Y)^2.
$$
Minimize this over the b's, imposing only the first 161 PGF coefficients nonnegative, including the atom. A positive lower bound excludes that pole vector. A negative value alone does not give a feasible law. This test extends the PGF approach of [Ait-Haddou §2](https://arxiv.org/pdf/2611.06941) to a search with unequal signed ratios. [conjecture] Priority of this test is uncertain.

[numerical] For each degree the seed was 800+s. Four groups of 180 draws used positive ratios, signed ratios, one zero, and Gaussian perturbations around the repeated pole. The search rejected max absolute ratio above 0.9 and negative dominance. It used Nelder-Mead from the three best draws per group, allowing the zero and signs to move, and separately Powell in mean and contrast coordinates from the best three nearby draws. The [first log](r8d_real.txt) and [Powell log](r8d_polish.txt) include every optimizer endpoint, unsuccessful runs, rejected or infeasible draw counts and LP statuses. The Powell run repeats the samples. Counts below are for the first run alone.

|s|LP success / reported infeasible|Nelder-Mead converged / 12|repeated-pole gap|gap for evenly spaced offsets from -0.001 to 0.001|
|---|---|---|---|---|
|6|8616 / 689|1|−7.55e−15|0.0001251191|
|7|7782 / 795|3|0|0.0000700001|
|8|8249 / 460|0|−8.53e−14|0.0001003796|

[numerical] The other 32 runs hit 450 iterations. All nine Powell runs reported convergence. The apparent best degree-eight gap was −5.848e−7, near coincident poles. This was a false positive at the reported parameters. The degree-seven near-zero negatives were also spurious. The LPs used default HiGHS tolerances. The search does not control the continuum, distant poles near the unit circle, or the effects of finite precision on the search path.

### [computer-assisted proof] Checking all nine Powell endpoints

Interpret each printed decimal vector exactly. Let $a_k$ be the coefficients of $\prod_i(1-x_iw)^{-1}$, with negative indices zero. For each omitted index in the union of I and zero, try the remaining s−1 indices S. The [checker](r8d_check.py) solves and verifies over the rationals
$$
j^2=c+dj+\sum_{k\in S}u_k a_{k-j},\quad 0\le j\le s,\qquad u_k\ge0.
$$
Multiplying by $b_j$ and summing bounds the gap below by $c+d(r-Y)+V-r-(r-Y)^2$. This is concave in r, so testing both ends of the certified 30-place cell suffices. The following integers in log order, multiplied by $10^{-20}$, are rigorous positive lower bounds for the nine vectors.

|s|first|second|third|
|---|---:|---:|---:|
|6|13065336674531054|225578460888339016|14663698797489007|
|7|410504|1433550|923318|
|8|43036998967831|43043368042997|56876639070599|

[historical conjecture, since proved in Theorem G] $D_s=B_s$ at 6, 7 and 8. The repeated pole attains the target, the symmetric splits worsened the objective and no tested alternative provided verified improvement. A global upper certificate for unequal poles remains open.
