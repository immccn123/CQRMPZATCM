"""
Generate 3 publication-grade vector PDF + 300-DPI PNG figures for the revised manuscript:
  - fig1_operator_duel: (a) Controlled 4-way Operator Duel (T-count + move-count collapse);
                        (b) Exact 2D Weight-23/24 Lossless Pruning Factor + Expected-O(m) Speedup.
  - fig2_orthogonal_stacking: (a) Orthogonal stacking over Vandaele/VarTODD (gf_comparison.csv, k=4..10);
                              (b) Orthogonal stacking over Khoruzhii polytof best CP matrices (k=4..10).
  - fig3_scaling_and_barrier: (a) Unstructured random cubic tensor scaling (n=6..12);
                              (b) Nullspace floor collapse barrier in 1D TODD.
"""
import json
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

os.makedirs("paper/figures", exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.8,
    "axes.titlesize": 10.5,
    "axes.labelsize": 10.0,
    "xtick.labelsize": 9.0,
    "ytick.labelsize": 9.0,
    "legend.fontsize": 8.4,
    "figure.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def info_theoretic_lower_bound(n):
    bits_needed = math.comb(n, 3)
    N = (1 << n) - 1
    total = 1  # j = 0 term
    comb_val = 1
    for m in range(1, N):
        comb_val = comb_val * (N - m + 1) // m
        total += comb_val
        if total.bit_length() - 1 >= bits_needed:
            if math.log2(total) >= bits_needed:
                return m
    return N


def make_fig1_operator_duel():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.35), gridspec_kw={"width_ratios": [1.25, 1.0]})

    # Panel (a): Controlled 4-Way Policy Duel loaded directly from archived run JSON
    with open("data/results/results_operator_duel_archived.json") as f:
        duel_data = json.load(f)["benchmarks"]
    benches = [b["label"] for b in duel_data]
    op1 = np.array([b["op1_mean"] for b in duel_data])
    op2 = np.array([b["op2_mean"] for b in duel_data])
    op3 = np.array([b["op3_mean"] for b in duel_data])
    op4 = np.array([b["op4_mean"] for b in duel_data])

    # Plot % T-count reduction relative to Op1 (Anchored-4Cube) so all 6 benchmarks share a crisp scale!
    g2 = 100.0 * (op1 - op2) / op1
    g3 = 100.0 * (op1 - op3) / op1
    g4 = 100.0 * (op1 - op4) / op1

    x = np.arange(len(benches))
    w = 0.25
    ax1.axhline(0, color="#475569", lw=0.9, zorder=1)
    ax1.bar(x - w, g2, width=w * 0.92, color="#60a5fa", label="Op2: 3D-Quot (No Zero-Coset)", zorder=3)
    ax1.bar(x,     g3, width=w * 0.92, color="#2563eb", label="Op3: 3D-Quot Expected-O(m)", zorder=3)
    ax1.bar(x + w, g4, width=w * 0.92, color="#dc2626", edgecolor="#1e293b", lw=0.7,
            label="Op4: 3D-O(m) + Exact 2D-RM24 Policy", zorder=3)

    # Compute accepted-move / sampling-attempt ratio (Op3 / Op1) dynamically from JSON counts
    for i, b in enumerate(duel_data):
        r = (b["op3_acc"] / b["op3_att"]) / (b["op1_acc"] / b["op1_att"])
        top_y = max(g2[i], g3[i], g4[i])
        ax1.text(x[i], top_y + 0.55, f"Acc/Att:\n{r:.1f}x", ha="center", va="bottom",
                 fontsize=7.5, fontweight="bold", color="#1e3a8a")

    ax1.set_xticks(x)
    ax1.set_xticklabels(benches)
    ax1.set_ylabel("Mean T-Count Reduction vs. Anchored 4-Cube (%)")
    ax1.set_ylim(-1.0, 17.5)
    ax1.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="#e2e8f0")
    ax1.set_title("(a) Controlled 4-Way Policy Duel (Archived Run, Matched Budget)")

    # Panel (b): Exact 2D Weight-23/24 Lossless Pruning (Log scale: Naive C(k,3) vs Balanced-Split Phase 1)
    circs = ["gf2^4\n(m=39)", "gf2^5\n(m=59)", "gf2^6\n(m=77)", "gf2^7\n(m=119)", "gf2^8\n(m=167)", "gf2^9\n(m=183)"]
    naive_triples = np.array([7081.0, 27399.0, 64009.0, 247767.0, 702729.0, 929917.0])
    # Display max(1.0, p1) on log scale, annotating exact average (including 0.0)
    p1_exact = np.array([0.0, 9.9, 0.0, 9.7, 0.0, 45.9])
    p1_plot = np.maximum(p1_exact, 0.6)
    us_m1 = [0.2, 0.3, 0.5, 0.7, 1.2, 1.4]

    xb = np.arange(len(circs))
    wb = 0.36
    ax2.bar(xb - wb / 2, naive_triples, width=wb, color="#94a3b8", label="Naive Exact 6-XOR MITM: C(k,3)", zorder=3)
    ax2.bar(xb + wb / 2, p1_plot, width=wb, color="#059669", edgecolor="#064e3b", lw=0.7,
            label="Balanced-Split Phase 1 (Exact, tau=-1; 0.0 plotted at 0.6)", zorder=3)
    ax2.set_yscale("log")
    ax2.set_ylim(0.3, 8e6)
    for i in range(len(circs)):
        lbl = f"{p1_exact[i]:.1f}\n({us_m1[i]:.1f}us)"
        ax2.text(xb[i] + wb / 2, p1_plot[i] * 1.45, lbl, ha="center", va="bottom",
                 fontsize=7.3, fontweight="bold", color="#065f46")

    ax2.set_xticks(xb)
    ax2.set_xticklabels(circs)
    ax2.set_ylabel("Triples Materialized per 2D Subspace U (Log Scale)")
    ax2.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
    ax2.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="#e2e8f0")
    ax2.set_title("(b) Exact 2D Weight-23/24 Lossless Pruning & Runtime")

    plt.tight_layout()
    fig.savefig("paper/figures/fig1_operator_duel.pdf")
    fig.savefig("paper/figures/fig1_operator_duel.png", dpi=300)
    plt.close(fig)


def make_fig2_orthogonal_stacking():
    with open("data/results/results_stack_sota.json") as f:
        data_fs = {r["name"]: r for r in json.load(f)}
    with open("data/results/results_stack_official_vartodd.json") as f:
        data_vt = {r["name"]: r for r in json.load(f)}

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.45))
    ks = [4, 5, 6, 7, 8, 9, 10]
    labels = [f"GF(2^{k})" for k in ks]
    x = np.arange(len(ks))

    # Panel (a): Vandaele Suite — Published VarTODD CSV vs 16-Seed Official VarTODD C++ vs Direct Post-Opt vs Best Stacked
    vt_csv = [41, 71, 103, 117, 139, 229, 255]
    vt_16 = [data_vt[f"vandaele_gf2{k}"]["vartodd_official_t"] for k in ks]
    vt_direct_stack = [data_vt[f"vandaele_gf2{k}"]["stacked_after_vartodd_t"] for k in ks]
    best_stack = [min(vt_direct_stack[i], data_fs[f"vandaele_gf2{k}"]["stacked_t"]) for i, k in enumerate(ks)]

    w = 0.20
    ax1.bar(x - 1.5 * w, vt_csv,          width=w * 0.92, color="#f59e0b", label="VarTODD (gf_comparison.csv)", zorder=3)
    ax1.bar(x - 0.5 * w, vt_16,           width=w * 0.92, color="#60a5fa", label="Official VarTODD C++ (16 seeds)", zorder=3)
    ax1.bar(x + 0.5 * w, vt_direct_stack, width=w * 0.92, color="#ef4444", label="+ Direct Stack on Official VarTODD", zorder=3)
    ax1.bar(x + 1.5 * w, best_stack,      width=w * 0.92, color="#991b1b", edgecolor="#1e293b", lw=0.7,
            label="Best Stacked (FS-TODD / VarTODD)", zorder=3)

    for i in range(len(ks)):
        ax1.text(x[i] + 1.5 * w, best_stack[i] + 3.0, f"{best_stack[i]}", ha="center", va="bottom",
                 fontsize=7.6, fontweight="bold", color="#7f1d1d")
        if i == 1:
            d_dir = vt_16[i] - vt_direct_stack[i]
            d_csv = vt_csv[i] - best_stack[i]
            ax1.annotate(f"-{d_dir} direct\n(-{d_csv} vs CSV)", xy=(x[i] + 0.5 * w, vt_direct_stack[i] + 4),
                         xytext=(x[i] + 0.35, 112), ha="center", va="bottom", fontsize=7.2, fontweight="bold",
                         color="#991b1b", arrowprops=dict(arrowstyle="->", color="#991b1b", lw=0.7),
                         bbox=dict(boxstyle="round,pad=0.18", fc="#fef2f2", ec="#fca5a5", lw=0.6))
        elif i == 2:
            d_dir = vt_16[i] - vt_direct_stack[i]
            rm24_i = data_vt[f"vandaele_gf2{ks[i]}"]["moves_rm24_imp"]
            ax1.annotate(f"-{d_dir} direct\n({rm24_i}i RM24, 16w)", xy=(x[i] + 0.5 * w, vt_direct_stack[i] + 4),
                         xytext=(x[i] + 0.55, 134), ha="center", va="bottom", fontsize=7.0, fontweight="bold",
                         color="#991b1b", arrowprops=dict(arrowstyle="->", color="#991b1b", lw=0.7),
                         bbox=dict(boxstyle="round,pad=0.18", fc="#fef2f2", ec="#fca5a5", lw=0.6))

    ax1.set_xticks(x)
    ax1.set_xticklabels(labels)
    ax1.set_ylabel("Strict 0-Ancilla T-Count (Lower is Better)")
    ax1.set_ylim(0, 295)
    ax1.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="#e2e8f0", fontsize=7.8)
    ax1.set_title("(a) Vandaele Suite: Direct Stacking on Official VarTODD C++")

    # Panel (b): Khoruzhii polytof Best CP Suite — Init vs 16-Seed Official VarTODD C++ vs Direct Post-Opt
    k_init = [data_fs[f"khoruzhii_gf2{k}"]["init_t"] for k in ks]
    k_vt16 = [data_vt[f"khoruzhii_gf2{k}"]["vartodd_official_t"] for k in ks]
    k_direct = [data_vt[f"khoruzhii_gf2{k}"]["stacked_after_vartodd_t"] for k in ks]

    wb = 0.26
    ax2.bar(x - wb, k_init,   width=wb * 0.92, color="#cbd5e1", label="PolyTof CP-Rank Init (Khoruzhii)", zorder=3)
    ax2.bar(x,      k_vt16,   width=wb * 0.92, color="#60a5fa", label="Official VarTODD C++ (16 seeds)", zorder=3)
    ax2.bar(x + wb, k_direct, width=wb * 0.92, color="#7c3aed", edgecolor="#1e293b", lw=0.7,
            label="+ Direct Stack on Official VarTODD", zorder=3)

    for i in range(len(ks)):
        gain = k_vt16[i] - k_direct[i]
        ax2.text(x[i] + wb, k_direct[i] + 3.0, f"{k_direct[i]}", ha="center", va="bottom",
                 fontsize=7.8, fontweight="bold", color="#5b21b6")
        if gain > 0:
            ax2.text(x[i] + wb, k_direct[i] + 15.0, f"(-{gain})", ha="center", va="bottom",
                     fontsize=7.4, fontweight="bold", color="#6d28d9")

    ax2.set_xticks(x)
    ax2.set_xticklabels(labels)
    ax2.set_ylabel("Strict 0-Ancilla T-Count (Lower is Better)")
    ax2.set_ylim(0, 265)
    ax2.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
    ax2.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="#e2e8f0", fontsize=8.0)
    ax2.set_title("(b) Khoruzhii PolyTof Suite: Direct Stacking on Official VarTODD")

    plt.tight_layout()
    fig.savefig("paper/figures/fig2_orthogonal_stacking.pdf")
    fig.savefig("paper/figures/fig2_orthogonal_stacking.png", dpi=300)
    plt.close(fig)


def make_fig3_scaling_and_barrier():
    with open("data/results/results_scaling.json") as f:
        data = json.load(f)

    ns = np.array([d["n"] for d in data])
    todd_mean = np.array([d["todd_mean"] for d in data])
    todd_std = np.array([d["todd_std"] for d in data])
    wfg_mean = np.array([d["wfg_mean"] for d in data])
    wfg_std = np.array([d["wfg_std"] for d in data])
    lbs = np.array([info_theoretic_lower_bound(int(n)) for n in ns])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.2), gridspec_kw={"width_ratios": [1.35, 1.0]})

    # Panel (a): Scaling Law on 70 Random Dense Cubic Tensors
    ax1.errorbar(ns, todd_mean, yerr=todd_std, fmt="-s", color="#475569", lw=1.8, ms=5.5, capsize=3.5,
                 label="5x Multi-Start TODD (1D Shifts Only)", zorder=3)
    ax1.errorbar(ns, wfg_mean, yerr=wfg_std, fmt="-o", color="#dc2626", lw=2.2, ms=6.0, capsize=3.5,
                 label="Coset-Quotient RM Tunneling (Ours)", zorder=4)
    ax1.plot(ns, lbs, "--^", color="#059669", lw=1.5, ms=5.0,
             label=r"Counting Necessary Cond. $\log_2\!\sum_{j=0}^{m}\binom{2^n-1}{j}\geq\binom{n}{3}$", zorder=2)
    ax1.fill_between(ns, wfg_mean, todd_mean, color="#fca5a5", alpha=0.25, label="Observed RM Optimization Gap")

    ax1.annotate(
        "-23.8% vs TODD\n(55.4 -> 42.2)",
        xy=(12, 42.2), xytext=(10.35, 22.8),
        fontsize=8.3, fontweight="bold", color="#991b1b",
        arrowprops=dict(arrowstyle="->", color="#991b1b", lw=0.9),
        bbox=dict(boxstyle="round,pad=0.25", fc="#fef2f2", ec="#fca5a5", lw=0.7),
    )

    ax1.set_xlabel("Number of Qubits n")
    ax1.set_ylabel("Mean T-Count (10 Random Seeds / n)")
    ax1.set_xticks(ns)
    ax1.set_ylim(0, 66)
    ax1.grid(True, linestyle="--", alpha=0.35)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="#e2e8f0")
    ax1.set_title("(a) Unstructured 50%-Dense Random Cubic Tensors (70 Instances)")

    # Panel (b): Nullspace Floor Collapse Barrier + 3D O(m) Micro-Benchmark Inset
    cats = ["GF(2^4) Init\n(T=68)", "GF(2^4) TODD\n(T=49)", "GF(2^5) Init\n(T=115)", "GF(2^5) TODD\n(T=93)"]
    nullities = [10.32, 2.20, 26.11, 2.07]
    red_zs = [1218, 0, 3203, 0]
    cols = ["#93c5fd", "#ef4444", "#93c5fd", "#ef4444"]
    xb = np.arange(len(cats))
    ax2.bar(xb, nullities, width=0.52, color=cols, edgecolor="#1e293b", lw=0.7, zorder=3)
    for i, (nv, rz) in enumerate(zip(nullities, red_zs)):
        ax2.text(xb[i], nv + 0.65, f"{nv:.2f}\n(red={rz})", ha="center", va="bottom",
                 fontsize=7.9, fontweight="bold", color="#b91c1c" if rz == 0 else "#1e3a8a")
    ax2.axhline(2.1, color="#b91c1c", linestyle=":", lw=1.1, alpha=0.8)
    ax2.text(0.85, 22.5, "Irreducible 1D Floor:\n-78.7% to -92.1% nullity,\n0 reducible shifts",
             ha="center", va="center", fontsize=8.0, color="#991b1b",
             bbox=dict(boxstyle="round,pad=0.3", fc="#fef2f2", ec="#fca5a5", lw=0.7))
    ax2.set_xticks(xb)
    ax2.set_xticklabels(cats, fontsize=8.4)
    ax2.set_ylabel(r"Mean Pairwise Nullity $\overline{\dim\ker(M_z)}$")
    ax2.set_ylim(0, 31.5)
    ax2.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
    ax2.set_title("(b) Nullspace Floor Collapse in 1D TODD")

    plt.tight_layout()
    fig.savefig("paper/figures/fig3_scaling_and_barrier.pdf")
    fig.savefig("paper/figures/fig3_scaling_and_barrier.png", dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    make_fig1_operator_duel()
    make_fig2_orthogonal_stacking()
    make_fig3_scaling_and_barrier()
    print("Generated all 3 updated publication figures in paper/figures/!")
