# Upstream Reference Parity Matrices

Each `*_ref.txt` file in this directory is a verbatim binary parity-matrix export of a published
upstream benchmark tensor used solely as the ground-truth reference for independent equivalence
certification of our 14 frontier post-optimization records:

- **DeepMind AlphaTensor-Quantum** (Ruiz et al., *Nature Machine Intelligence* 2025, `no_gadgets` decompositions): `wang_gf_2pow10_mult_comp1`, `wang_hamming_15_high_block8`, `wang_qcla_mod_7_block2`, `atq_gf_2pow7_mult_comp1`.
- **Haosen Wang (`tcount-rm-lns`, 2026)**: published post-optimized starting counts on the first three circuits above (194, 97, 102).
- **GigaEvo-VarTODD** (Fisher et al., arXiv:2603.29894, 2026, `evolution_results/`): `giga_gf25`, `giga_gf26`, `giga_gf29`, `giga_gf210`, `giga_gf210_khor`, `giga_gf211`, `giga_gf212`, `giga_gf214`, `giga_gf215`, `giga_gf216`.
