#!/usr/bin/env python3
"""Draw the frequency-depth frontier from the v2.1 tail-risk results.

Each point pair is a (p_cat, g_cat) cell: the no-technology outcome (gray
circle) and the reference-priced package (blue square). Arrows point from the
no-technology outcome to the package. The figure shows the package's
depth-probability trade-off: low-catastrophe cells move down-left (both
margins improve), high-catastrophe cells move down-right (depth falls,
probability rises). Selected cells are labeled; the baseline cell
(p_cat=0.08, g_cat=2.2) carries a red ring and a red arrow.

Run with the pinned QuantEcon venv:
  tools/quantecon/.venv/Scripts/python.exe \
    projects/AIClimateFoodSecurity/simulations/frontier_figure.py
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.ticker import FormatStrFormatter  # noqa: E402

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RESULTS = HERE / "results" / "scenario-tail-risk.json"
OUT = ROOT / "paper" / "AIClimateFoodSecurity" / "figures" / "fig1-frontier.png"
OUT_ZH = ROOT / "paper" / "AIClimateFoodSecurityZh" / "figures" / "fig1-frontier-zh.png"

BASELINE = (0.08, 2.2)
# Sparse callouts: the baseline and the two corners of the grid.  The full
# grid is reported in Supplementary Appendix C.
CALLOUTS = {
    (0.04, 1.8): (0.112, 0.020),
    (0.08, 2.2): (0.305, 0.043),
    (0.12, 2.2): (0.398, 0.058),
}


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--lang", choices=("en", "zh"), default="en")
    args = parser.parse_args()
    zh = args.lang == "zh"
    out = OUT_ZH if zh else OUT
    if zh:
        matplotlib.rcParams["font.sans-serif"] = ["Microsoft YaHei", "SimHei"]
        matplotlib.rcParams["font.family"] = "sans-serif"
        matplotlib.rcParams["axes.unicode_minus"] = False
    labels = {
        "xlabel": "短缺概率" if zh else "Shortfall probability",
        "ylabel": "期望短缺深度（吨/公顷）" if zh else "Expected shortfall depth (t/ha)",
        "no_tech": "无技术" if zh else "No technology",
        "package": "参照定价组合" if zh else "Reference-priced package",
        "baseline": "基线单元\n(0.08, 2.2)" if zh else "Baseline cell\n(0.08, 2.2)",
    }
    data = json.loads(RESULTS.read_text(encoding="utf-8"))
    rows = data["outputs"]["sensitivity_tail"]
    fig, ax = plt.subplots(figsize=(6.4, 4.2), dpi=300)

    no_x, no_y, pkg_x, pkg_y = [], [], [], []
    baseline_xy = None
    for row in rows:
        p0, e0 = row["no_prob"], row["no_es"]
        p1, e1 = row["ins_prob"], row["ins_es"]
        key = (round(row["p_cat"], 2), round(row["g_cat"], 1))
        baseline = key == BASELINE
        if baseline:
            baseline_xy = (p1, e1)
            arrowprops = {
                "arrowstyle": "-|>",
                "color": "#c62828",
                "lw": 1.2,
                "alpha": 0.9,
                "mutation_scale": 10,
                "shrinkA": 2,
                "shrinkB": 2,
            }
        else:
            arrowprops = {
                "arrowstyle": "-|>",
                "color": "0.45",
                "lw": 0.6,
                "alpha": 0.42,
                "mutation_scale": 8,
                "shrinkA": 2,
                "shrinkB": 2,
            }
        ax.annotate("", xy=(p1, e1), xytext=(p0, e0), arrowprops=arrowprops)
        no_x.append(p0)
        no_y.append(e0)
        pkg_x.append(p1)
        pkg_y.append(e1)

    ax.scatter(no_x, no_y, s=26, c="0.55", marker="o", zorder=3, linewidths=0)
    ax.scatter(pkg_x, pkg_y, s=30, c="#1f5fa8", marker="s", zorder=3, linewidths=0)

    if baseline_xy is not None:
        ax.scatter(
            [baseline_xy[0]],
            [baseline_xy[1]],
            s=170,
            facecolors="none",
            edgecolors="#c62828",
            linewidths=1.3,
            zorder=4,
        )

    for key, xytext in CALLOUTS.items():
        row = next(
            r
            for r in rows
            if (round(r["p_cat"], 2), round(r["g_cat"], 1)) == key
        )
        target = (row["ins_prob"], row["ins_es"])
        text = labels["baseline"] if key == BASELINE else f"({key[0]:.2f}, {key[1]:.1f})"
        color = "#c62828" if key == BASELINE else "0.25"
        ax.annotate(
            text,
            xy=target,
            xytext=xytext,
            textcoords="data",
            fontsize=8,
            color=color,
            ha="left",
            va="bottom",
            arrowprops={
                "arrowstyle": "-",
                "color": color,
                "lw": 0.6,
                "alpha": 0.8,
                "shrinkA": 2,
                "shrinkB": 4,
            },
            zorder=5,
        )

    ax.set_xlabel(labels["xlabel"], fontsize=11)
    ax.set_ylabel(labels["ylabel"], fontsize=11)
    ax.set_xlim(0.10, 0.48)
    ax.set_ylim(0.0, 0.15)
    ax.set_xticks([0.10, 0.15, 0.20, 0.25, 0.30, 0.35, 0.40, 0.45])
    ax.set_yticks([0.00, 0.02, 0.04, 0.06, 0.08, 0.10, 0.12, 0.14])
    ax.xaxis.set_major_formatter(FormatStrFormatter("%.2f"))
    ax.yaxis.set_major_formatter(FormatStrFormatter("%.2f"))
    ax.tick_params(labelsize=9)
    for spine in ax.spines.values():
        spine.set_linewidth(0.8)
    ax.set_axisbelow(True)
    ax.grid(True, color="0.92", lw=0.6)
    ax.legend(
        handles=[
            plt.Line2D(
                [],
                [],
                marker="o",
                linestyle="none",
                color="0.55",
                ms=5.5,
                label=labels["no_tech"],
            ),
            plt.Line2D(
                [],
                [],
                marker="s",
                linestyle="none",
                color="#1f5fa8",
                ms=6,
                label=labels["package"],
            ),
        ],
        loc="upper left",
        bbox_to_anchor=(0.012, 0.988),
        fontsize=8.5,
        frameon=False,
        borderaxespad=0.4,
        handletextpad=0.5,
        labelspacing=0.4,
    )
    fig.tight_layout(pad=0.4)
    out.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"[frontier] wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
