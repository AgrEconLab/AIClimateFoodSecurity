#!/usr/bin/env python3
"""Draw the frequency-depth frontier from the v2.1 tail-risk results.

Each point pair is a (p_cat, g_cat) cell: the no-technology outcome (gray
circle) and the reference-priced package (blue square). Arrows point from the
no-technology outcome to the package. The figure shows the package's
depth-probability trade-off: low-catastrophe cells move down-left (both
margins improve), high-catastrophe cells move down-right (depth falls,
probability rises). The baseline cell (p_cat=0.08, g_cat=2.2) carries a red
ring.

Run with the pinned QuantEcon venv:
  tools/quantecon/.venv/Scripts/python.exe \
    projects/AIClimateFoodSecurity/simulations/frontier_figure.py
"""

from __future__ import annotations

import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RESULTS = HERE / "results" / "scenario-tail-risk.json"
OUT = ROOT / "paper" / "AIClimateFoodSecurity" / "figures" / "fig1-frontier.png"


BASELINE = (0.08, 2.2)


def main() -> int:
    data = json.loads(RESULTS.read_text(encoding="utf-8"))
    rows = data["outputs"]["sensitivity_tail"]
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    for row in rows:
        p0 = row["no_prob"]
        e0 = row["no_es"]
        p1 = row["ins_prob"]
        e1 = row["ins_es"]
        baseline = (
            abs(row["p_cat"] - BASELINE[0]) < 1e-9
            and abs(row["g_cat"] - BASELINE[1]) < 1e-9
        )
        ax.annotate(
            "",
            xy=(p1, e1),
            xytext=(p0, e0),
            arrowprops={"arrowstyle": "->", "color": "0.45", "lw": 0.8},
        )
        ax.scatter([p0], [e0], s=22, c="0.55", marker="o", zorder=3)
        ax.scatter([p1], [e1], s=26, c="#1f5fa8", marker="s", zorder=3)
        if baseline:
            ax.scatter(
                [p1],
                [e1],
                s=130,
                facecolors="none",
                edgecolors="#c62828",
                linewidths=1.1,
                zorder=4,
            )
        ax.annotate(
            f"{row['p_cat']:.2f},{row['g_cat']:.1f}",
            (p1, e1),
            textcoords="offset points",
            xytext=(3, 3),
            fontsize=7,
            color="0.25",
        )
    ax.set_xlabel("Shortfall probability")
    ax.set_ylabel("Expected shortfall depth (t/ha)")
    ax.grid(True, color="0.9", lw=0.6)
    ax.set_xlim(0.0, 0.50)
    ax.set_ylim(0.0, 0.16)
    ax.legend(
        handles=[
            plt.Line2D(
                [],
                [],
                marker="o",
                linestyle="none",
                color="0.55",
                ms=5,
                label="No technology",
            ),
            plt.Line2D(
                [],
                [],
                marker="s",
                linestyle="none",
                color="#1f5fa8",
                ms=5.5,
                label="Reference-priced package",
            ),
            plt.Line2D(
                [],
                [],
                marker="o",
                linestyle="none",
                markeredgecolor="#c62828",
                markerfacecolor="none",
                ms=9,
                label="Baseline cell (0.08, 2.2)",
            ),
        ],
        loc="lower left",
        fontsize=7,
        frameon=False,
    )
    fig.tight_layout()
    OUT.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT, dpi=300)
    plt.close(fig)
    print(f"[frontier] wrote {OUT}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
