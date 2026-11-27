# Entanglement-Assisted Zero-Error Capacity: A Counterexample to Li–Zuiddam Conjecture 19

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24562494.svg)](https://doi.org/10.5281/zenodo.24562494)

This preprint presents a 112-vertex counterexample to the longstanding conjecture that the entanglement-assisted Shannon capacity of every graph equals its Lovász number (Conjecture 19 in Li and Zuiddam, 2021).

For the point graph $G$ of the elliptic quadric $Q^-(5,3)$, equivalently the generalized quadrangle $GQ(3,9)$, we prove that

$$
\alpha_*(G^{\boxtimes n})\leq (136/5)^n,\qquad n\geq 1,
$$

and hence

$$
\boxed{\Theta_*(G)\leq136/5=27.2<28=\vartheta(G).}
$$

The bound holds for every block length and arbitrary finite-dimensional shared entanglement. It is an asymptotic separation, not merely a one-shot separation.

**[Read the preprint (PDF)](paper/main.pdf)** · [LaTeX source](paper/main.tex) · [DOI](https://doi.org/10.5281/zenodo.24562494) · [Original conjecture](https://arxiv.org/abs/1810.00744v3)

## Main contributions

- An upper bound for entanglement-assisted zero-error codes based on a trace inequality, valid for all strong graph powers.
- An explicit 112-vertex counterexample with entanglement-assisted Shannon capacity at most $136/5$.
- Exact primal and dual semidefinite programming certificates establishing that $\vartheta(G)=28$.
- Exact arithmetic verification in Python and a Lean 4 formalization of the matrix-model capacity separation.

## Implications for the asymptotic spectrum

By the spectral characterization of entanglement-assisted Shannon capacity established by Li and Zuiddam,

$$
\Theta_*(G)=\min_{\phi\in\mathbf{X}(\mathcal{G},\leq_*)}\phi(G).
$$

Our result therefore implies the existence of a spectral point $\phi$ satisfying

$$
\phi(G)\leq 27.2<28=\vartheta(G).
$$

Consequently, the Lovász number is not the pointwise minimum of the entanglement-assisted asymptotic spectrum.

This complements the recent work of [Mghirbi and Douglas (2026)](https://arxiv.org/abs/2610.20775) on the construction of a continuum of spectral points. The present proof does not explicitly construct a spectral point attaining the separation.

## Reproduce the results

### Python: exact finite certificates

Python 3 is sufficient; no third-party packages are required.

From the repository root, run:

```sh
python verify.py
```

Expected output:

```text
Verified GQ(3,9): 112 vertices, trace bound 136/5, Lovasz number 28.
```

The script enumerates the isotropic projective points over $\mathbb{F}_3$ and verifies the graph identities, trace bound certificate, and Lovász number certificates in exact arithmetic. The general operator inequality is established in the paper and formalized in Lean.

### Lean 4: formal proof

With [elan](https://github.com/leanprover/elan) installed, run:

```sh
cd lean
lake exe cache get
lake build
```

The project pins Lean 4.24.0 and mathlib.

| File | Contents |
| --- | --- |
| [CapacityTraceBound.lean](lean/QuantumOpen/CapacityTraceBound.lean) | Trace bound and tensor-power extension |
| [CapacityQuadrangle.lean](lean/QuantumOpen/CapacityQuadrangle.lean) | Graph construction and SDP certificates |
| [StrictCapacityGap.lean](lean/QuantumOpen/StrictCapacityGap.lean) | Operational supremum and `CapacityReview.strict_capacity_gap` |

The formalization covers the positive-matrix code model for arbitrary positive finite receiver dimension. The correspondence between this model and physical codes via purification and POVMs is established in the paper.

The graph enumeration uses `native_decide`; the axiom report includes `Lean.ofReduceBool` and `Lean.trustCompiler` alongside the standard mathlib axioms.

### LaTeX

```sh
cd paper
tectonic main.tex
```

## Research context

This work was motivated in part by OpenAI's November 24, 2026 research release on Euclidean geometry in the asymptotic spectrum of tensors. The proof does not rely on the new theorems established in that release.

This is a research preprint. Independent verification, corrections, and discussion are welcome.

## Citation and contact

If you use this result, proof, certificates, or code in academic work, please cite:

> SMC. (2026). *A classical channel whose entanglement-assisted zero-error capacity is below the Lovász number*. Preprint. https://doi.org/10.5281/zenodo.24562494

```bibtex
@unpublished{SMC2026EntanglementCapacity,
  author = {SMC},
  title  = {A classical channel whose entanglement-assisted zero-error
            capacity is below the {Lov\'asz} number},
  year   = {2026},
  note   = {Preprint},
  doi    = {10.5281/zenodo.24562494},
  url    = {https://doi.org/10.5281/zenodo.24562494}
}
```

**Author:** SMC

**Contact:** [changSM@buaa.edu.cn](mailto:changSM@buaa.edu.cn)

Feedback, citations, and research discussions are welcome via email or GitHub Issues. If you find this work useful, please star the repository.

## Keywords

Entanglement-assisted zero-error capacity; entanglement-assisted Shannon capacity; Li–Zuiddam Conjecture 19; Lovász theta function; asymptotic spectrum of graphs; quantum information theory; strongly regular graphs; generalized quadrangles; Haemers bound; semidefinite programming; Lean 4; formal verification.
