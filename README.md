# Lorentz Mirror Model in Lean

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25815717.svg)](https://doi.org/10.5281/zenodo.25815717)

This repository documents Lean-verified mathematical results obtained in a research project conducted by [Xuesong Fu](https://github.com/Cedrus1112) ([fuxs@smail.xtu.edu.cn](mailto:fuxs@smail.xtu.edu.cn)), [Zhenyao Sun](https://github.com/zhenyao-sun) ([zhenyao.sun@gmail.com](mailto:zhenyao.sun@gmail.com)), and Xingcheng Xu, with substantial assistance from frontier large language models.

## Formalized results

### Result 1

For the i.i.d. Lorentz mirror model on the square lattice, with mirror density $q\in(0,1)$ and equally likely mirror orientations, almost surely every trajectory is a finite closed circuit.

### Result 2

For every fixed dimension $d\geq 3$, consider the i.i.d. Lorentz mirror model in which each vertex is assigned the straight pairing with probability $1-p$ and a uniformly sampled perfect matching with probability $p$.

- **Escape.** For sufficiently small $p>0$, a trajectory escapes with positive probability, and almost surely there are infinitely many distinct infinite trajectories. The probability of closure is asymptotic to $C_dp$ as $p\downarrow 0$, where $C_d>0$ is an explicit dimension-dependent constant.

- **Diffusion.** Conditional on escape, the trajectory under diffusive scaling $\sqrt{p/n}$ converges to Brownian motion with covariance $v_d(p)tI_d$, where

  $$\lim_{p\downarrow 0}v_d(p)=\frac{2d-1}{d(d-1)}.$$

## Lean code

The formalizations are organized into two independent Lean projects:

- [`Lorentz-2D-Lean`](./Lorentz-2D-Lean)
- [`Lorentz-3D-Plus-Lean`](./Lorentz-3D-Plus-Lean)

Each project specifies its own Lean toolchain and dependencies. To build either project, run `lake build` from the corresponding directory.

## Citation

If you use or build upon these results, please cite:

> X. Fu, Z. Sun and X. Xu, *Lorentz Mirror Model in Lean*, version 1.0.0, Zenodo, 2026. [https://doi.org/10.5281/zenodo.25815717](https://doi.org/10.5281/zenodo.25815717).

## License

The Lean code is released under the [MIT License](./LICENSE).
