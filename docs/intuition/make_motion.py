"""One-factor testing, shown on one fixed simulated batch.

Install Pillow with python -m pip install Pillow, then run python make_motion.py.
The GIF is written next to this file.
"""

from math import sin, tau
from random import Random
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

SIZE = (840, 420)
S = 2
NAVY, TEXT, DIM = "#0B192B", "#FFF8E8", "#AEC3D9"
MINT, GOLD, CORAL = "#57E1C5", "#FFCA61", "#FF8977"
GRID = "#2A435F"


@lru_cache(None)
def font(size, style):
    windows, dejavu = {
        "body": ("segoeui", "DejaVuSans"),
        "bold": ("segoeuib", "DejaVuSans-Bold"),
        "mono": ("consola", "DejaVuSansMono"),
    }[style]
    for name in (f"C:/Windows/Fonts/{windows}.ttf", f"{dejavu}.ttf"):
        try:
            return ImageFont.truetype(name, S * size)
        except OSError:
            pass
    return ImageFont.load_default(size=S * size)


class Canvas:
    def __init__(self):
        self.image = Image.new("RGB", tuple(S * n for n in SIZE), NAVY)
        self.draw = ImageDraw.Draw(self.image)

    def label(self, x, y, text, size=17, color=TEXT, style="body", anchor="lm"):
        self.draw.text((S*x, S*y), text, color, font(size, style), anchor=anchor)

    def line(self, pts, color=GRID, width=1):
        self.draw.line([(round(S*x), round(S*y)) for x, y in pts],
                       color, round(S * width), joint="curve")

    def dot(self, x, y, r, color):
        self.draw.ellipse(((x-r)*S, (y-r)*S, (x+r)*S, (y+r)*S), color)

    def render(self):
        return self.image.resize(SIZE, Image.Resampling.LANCZOS)


COUNT = 80
N, PI, MU, RHO = 52, .25, 2, .5
rng = Random(470)
signal = [rng.random() < PI for _ in range(N)]
# Hold the labels and idiosyncratic noise fixed. Only the common term changes.
base = [MU*h + (1-RHO)**.5*rng.gauss(0, 1) for h in signal]
reference = 1.0
amplitude = 1.1


def x(score):
    return 45 + (score+3)*77


def stack():
    """Choose vertical positions once, retaining exact horizontal scores."""
    ends = {}
    lanes = {}
    for i in sorted(range(N), key=base.__getitem__):
        col = x(base[i])
        lane = next(l for l in (0, 1, -1, 2, -2, 3, -3, 4, -4)
                    if col-ends.get(l, -100) >= 13)
        lanes[i] = lane
        ends[lane] = col
    middle = (max(lanes.values())+min(lanes.values()))/2
    return [12.5*(lanes[i]-middle) for i in range(N)]


dy = stack()
assert max(map(abs, dy)) < 45
assert min(base)-amplitude > -3 and max(base)+amplitude < 4


def frame(i):
    c = Canvas()
    shift = amplitude*sin(tau*i/COUNT)
    raw = [v+shift for v in base]
    estimate = sum(raw)/N - PI*MU
    assert abs(estimate-shift-(sum(base)/N - PI*MU)) < 1e-12
    c.label(34, 33, "One shift across 52 scores", 26, TEXT, "bold")
    for xpos, name, color in [(430, "Noise", CORAL), (531, "Signal", MINT)]:
        c.dot(xpos, 34, 5.5, color)
        c.label(xpos+14, 33, name, 17)
    c.label(807, 34, f"Shift {shift:+.2f}", 19, GOLD, "mono", "rm")
    c.line([(34, 63), (806, 63)])
    for row, (title, cut) in enumerate([("Fixed cutoff", reference),
                                       ("Cutoff from the batch mean", reference+estimate)]):
        mid = 149 + row*160
        chosen = [v >= cut for v in raw]
        false = sum(s and not h for s, h in zip(chosen, signal))
        missed = sum(not s and h for s, h in zip(chosen, signal))
        if row:
            assert (false, missed) == (2, 1)
        boundary = x(cut)
        c.label(36, mid-61, title, 19, TEXT, "bold")
        c.label(584, mid-61, f"Flag scores ≥ {cut:.2f}", 17, GOLD, "body", "rm")
        c.draw.rectangle((S*boundary, S*(mid-42), S*584, S*(mid+42)), "#213345")
        for tick in range(-3, 5):
            c.line([(x(tick), mid-41), (x(tick), mid+42)], GRID)
            c.label(x(tick), mid+56, str(tick), 15, DIM, "mono", "mm")
        c.line([(boundary, mid-44), (boundary, mid+44)], GOLD, 2)
        for col, offset, h in zip(raw, dy, signal):
            c.dot(x(col), mid+offset, 6, NAVY)
            c.dot(x(col), mid+offset, 5, MINT if h else CORAL)
        for y, value, text, color in [(mid-20, false, "False flags", CORAL),
                                       (mid+20, missed, "Missed signals", MINT)]:
            c.label(658, y, str(value), 25, color, "mono", "rm")
            c.label(670, y, text, 17)
    c.line([(34, 224), (806, 224)])
    c.label(420, 395, "Dots to the right of the gold line are flagged.", 17,
            DIM, "body", "mm")
    return c.render()


def save():
    # Keep one palette throughout so the labels do not shimmer between frames.
    palette = frame(0).quantize(colors=96)
    frames = [frame(i).quantize(palette=palette, dither=Image.Dither.NONE)
              for i in range(COUNT)]
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], duration=70, loop=0, disposal=1,
                   optimize=True)


if __name__ == "__main__":
    save()
