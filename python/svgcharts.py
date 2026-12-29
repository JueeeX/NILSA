#!/usr/bin/env python3
"""Minimal zero-dependency SVG chart helper (pure Python standard library)."""
import math

PALETTE = ["#1f77b4", "#d62728", "#2ca02c", "#9467bd", "#ff7f0e", "#8c564b"]


def _fmt(v):
    return f"{v:.4g}" if isinstance(v, float) else str(v)


def _ticks(lo, hi, n=5):
    if lo == hi:
        lo, hi = lo - 1, hi + 1
    step = (hi - lo) / (n - 1)
    return [lo + i * step for i in range(n)]


def _proj(x, lo, hi, x0, x1):
    return x0 + (x - lo) / (hi - lo) * (x1 - x0)


def line_chart(path, series, xlog=False, title="", xlabel="", ylabel="",
               w=680, h=420, ylog=False):
    """series: [(name, [(x, y), ...]), ...]；xlog/ylog 时取 log10（非正值点丢弃）。"""
    L, R, T, B = 64, 20, 40, 48
    pts = []
    for _, data in series:
        for (x, y) in data:
            if (xlog and x <= 0) or (ylog and y <= 0):
                continue
            pts.append((math.log10(x) if xlog else x, math.log10(y) if ylog else y))
    if not pts:
        raise ValueError("no plottable points")
    xlo, xhi = min(p[0] for p in pts), max(p[0] for p in pts)
    ylo, yhi = min(p[1] for p in pts), max(p[1] for p in pts)
    if ylo == yhi:
        ylo, yhi = ylo - 1, yhi + 1
    pad = (yhi - ylo) * 0.08
    ylo, yhi = ylo - pad, yhi + pad
    X = lambda x: _proj(x, xlo, xhi, L, w - R)
    Y = lambda y: _proj(y, ylo, yhi, h - B, T)
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" '
           f'viewBox="0 0 {w} {h}" font-family="Helvetica,Arial" font-size="12">',
           f'<text x="{w/2}" y="20" text-anchor="middle">{title}</text>',
           f'<text x="{(L+w-R)/2}" y="{h-8}" text-anchor="middle">{xlabel}</text>',
           f'<text x="16" y="{(T+h-B)/2}" text-anchor="middle" '
           f'transform="rotate(-90 16 {(T+h-B)/2})">{ylabel}</text>',
           f'<line x1="{L}" y1="{h-B}" x2="{w-R}" y2="{h-B}" stroke="#333"/>',
           f'<line x1="{L}" y1="{T}" x2="{L}" y2="{h-B}" stroke="#333"/>']
    for tv in _ticks(xlo, xhi):
        xv = X(tv)
        lbl = f"10^{_fmt(tv)}" if xlog else _fmt(tv)
        out.append(f'<line x1="{xv:.1f}" y1="{h-B}" x2="{xv:.1f}" y2="{h-B+4}" stroke="#333"/>')
        out.append(f'<text x="{xv:.1f}" y="{h-B+16}" text-anchor="middle">{lbl}</text>')
    for tv in _ticks(ylo, yhi):
        yv = Y(tv)
        lbl = f"10^{_fmt(tv)}" if ylog else _fmt(tv)
        out.append(f'<line x1="{L-4}" y1="{yv:.1f}" x2="{L}" y2="{yv:.1f}" stroke="#333"/>')
        out.append(f'<text x="{L-7}" y="{yv+4:.1f}" text-anchor="end">{lbl}</text>')
    for i, (name, data) in enumerate(series):
        col = PALETTE[i % len(PALETTE)]
        d = []
        for (x, y) in data:
            if (xlog and x <= 0) or (ylog and y <= 0):
                continue
            xv, yv = X(math.log10(x) if xlog else x), Y(math.log10(y) if ylog else y)
            d.append(f"{xv:.1f},{yv:.1f}")
        out.append(f'<polyline fill="none" stroke="{col}" stroke-width="2" '
                   f'points="{" ".join(d)}"/>')
        for p in d:
            xv, yv = p.split(",")
            out.append(f'<circle cx="{xv}" cy="{yv}" r="3" fill="{col}"/>')
        out.append(f'<rect x="{w-R-150}" y="{T+14*i}" width="12" height="4" fill="{col}"/>')
        out.append(f'<text x="{w-R-132}" y="{T+14*i+5}">{name}</text>')
    out.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")


def bar_chart(path, labels, values, title="", ylabel="", w=680, h=420):
    lo = min(0.0, min(values))
    hi = max(values) * 1.1 if values else 1.0
    if hi == lo:
        hi = lo + 1
    L, R, T, B = 64, 20, 40, 72
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" '
           f'viewBox="0 0 {w} {h}" font-family="Helvetica,Arial" font-size="12">',
           f'<text x="{w/2}" y="20" text-anchor="middle">{title}</text>',
           f'<text x="16" y="{(T+h-B)/2}" text-anchor="middle" '
           f'transform="rotate(-90 16 {(T+h-B)/2})">{ylabel}</text>',
           f'<line x1="{L}" y1="{h-B}" x2="{w-R}" y2="{h-B}" stroke="#333"/>']
    bw = (w - R - L) / max(1, len(values))
    for i, (lab, v) in enumerate(zip(labels, values)):
        yv = _proj(v, lo, hi, h - B, T)
        out.append(f'<rect x="{L + i*bw + bw*0.15:.1f}" y="{yv:.1f}" width="{bw*0.7:.1f}" '
                   f'height="{h - B - yv:.1f}" fill="{PALETTE[0]}"/>')
        out.append(f'<text x="{L + i*bw + bw/2:.1f}" y="{h - B + 16}" '
                   f'text-anchor="middle">{lab}</text>')
        out.append(f'<text x="{L + i*bw + bw/2:.1f}" y="{yv - 4:.1f}" '
                   f'text-anchor="middle">{_fmt(v)}</text>')
    out.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")
