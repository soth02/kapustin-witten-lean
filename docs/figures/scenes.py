"""Build the illustrations from this directory with ManimGX 0.1.1 and FFmpeg.

    manimgx render scenes.py BoundaryBends -r 960x540 --fps 16 -o boundary-bends.mp4
    manimgx render scenes.py CorrectionBudget -r 960x540 --fps 16 -o correction-budget.mp4
    manimgx render scenes.py OneStrandBend -r 1280x720 --fps 24 -o one-strand-bend.mp4

For each basename, extract its PNG at 4.9 s and make its looping GIF:

    ffmpeg -ss 4.9 -i NAME.mp4 -frames:v 1 NAME.png
    ffmpeg -i NAME.mp4 -filter_complex "fps=12,scale=800:-1:flags=lanczos,split[a][b];[a]palettegen=max_colors=96[p];[b][p]paletteuse=dither=bayer" -loop 0 NAME.gif
"""
import math

import manimgx as m
import numpy as np


PAPER = "#FAFAF6"
INK = "#182D38"
MUTED = "#415963"
GRID = "#CAD5D5"
TEAL = "#007C79"
ORANGE = "#AA472C"
FILL = "#CAE9E0"


def point(x, y):
    return np.array([x, y, 0.0])


def label(words, x, y, size=27, color=INK):
    return m.Text(words, font_size=size, color=color).move_to(point(x, y))


def line(a, b, color=GRID, width=2):
    return m.Line(a, b, color=color, stroke_width=width)


def profile(t):
    """One illustrative smooth plateau with compact support in [-1, 1]."""
    z = abs(t)
    if z <= 0.5:
        return 1
    if z >= 1:
        return 0
    a, b = math.exp(-1 / (1 - z)), math.exp(-1 / (z - 0.5))
    return a / (a + b)


def project(t, x, w):
    """An oblique linear projection of the three boundary coordinates."""
    return point(1.65*t + 0.16*x, 0.23*x + 1.05*w - 0.18)


def strand(x, amplitude, color):
    path = m.VMobject(stroke_color=color, stroke_width=6)
    path.set_points_as_corners([project(t, x, amplitude*profile(t))
                                for t in np.linspace(-2.7, 2.7, 135)])
    return path


class BoundaryBends(m.Scene):
    def construct(self):
        self.camera.background_color = PAPER
        self.add(label("Where do the bends occur?", 0, 3.22, 42))
        self.add(label("Oblique view of the boundary at height zero", 0, 2.55, 26, MUTED))
        for t in range(-2, 3):
            self.add(line(project(t, -5.5, 0), project(t, 5.5, 0)))
        for x in (-4, 0, 4):
            self.add(line(project(-2.85, x, 0), project(2.85, x, 0)))
        self.add(label("x = +4", 5.68, 1.18, 25, TEAL),
                 label("x = -4", 4.77, -1.59, 25, ORANGE))
        upper = strand(4, 0, TEAL)
        lower = strand(-4, 0, ORANGE)
        self.add(upper, lower)
        self.add(label("Only the middle of each strand moves.", 0, -2.52, 29),
                 label("Bend size is swept for illustration. Height and field values are omitted.", 0, -3.22, 21, MUTED))
        self.wait(1.4)
        self.play(m.Transform(upper, strand(4, 0.94, TEAL)), run_time=1.8)
        self.play(m.Transform(lower, strand(-4, -0.73, ORANGE)), run_time=1.6)
        self.wait(2)
        self.play(m.Transform(upper, strand(4, 0, TEAL)),
                  m.Transform(lower, strand(-4, 0, ORANGE)), run_time=1.6)
        self.wait(0.75)


class CorrectionBudget(m.Scene):
    def construct(self):
        self.camera.background_color = PAPER
        self.add(label("How large can the correction be?", 0, 3.22, 41),
                 label("A schematic of the theorem's bound", 0, 2.55, 26, MUTED))
        start = point(-4.8, -1.78)
        end = point(1.95, -1.78)
        top = point(1.95, 1.04)
        self.add(m.Polygon(start, end, top, fill_color=FILL, fill_opacity=1, stroke_width=0))
        self.add(line(start, point(-4.8, 1.95), INK, 3),
                 line(start, point(2.40, -1.78), INK, 3),
                 line(start, top, TEAL, 4),
                 line(point(-4.8, 1.65), point(2.42, 1.65), ORANGE, 3))
        for k in (0, 1, 2, 3, 4):
            low = -1.78 + k*0.60
            self.add(line(point(1.95, low), point(1.95, low+0.32), MUTED, 2))
        self.add(label("energy", -5.62, 1.82, 23),
                 label("fixed radius", 3.92, 1.65, 27, ORANGE),
                 label("linear ceiling", 3.92, 0.99, 27, TEAL),
                 label("bend cutoff", 1.95, -2.17, 23),
                 label("total bend size", -2.40, -2.20, 25))
        def bar(fraction):
            x = start[0] + fraction * (end[0] - start[0])
            return line(point(x, start[1]+0.015),
                        point(x, start[1]+fraction*(top[1]-start[1])), TEAL, 8)
        sweep = bar(0.17)
        self.add(sweep, label("The moving bar shows the allowed range at one bend size.", 0, -3.08, 25, MUTED))
        self.wait(1.2)
        self.play(m.Transform(sweep, bar(0.88)), run_time=3)
        self.wait(1.6)
        self.play(m.Transform(sweep, bar(0.17)), run_time=2.2)
        self.wait(0.85)


class OneStrandBend(m.Scene):
    """The page-five boundary example. Screen displacement is illustrative."""

    def construct(self):
        self.camera.background_color = "#102C37"
        cyan, amber = "#73E3D1", "#F6AA7A"
        pale, muted, grid = "#EFF8F5", "#B0CAD0", "#31505A"

        def xy(t, x, w=0):
            return point(1.63*t + .16*x - .29, .23*x + 1.18*w - .18)

        def curve(x, amount, color):
            path = m.VMobject(stroke_color=color, stroke_width=6)
            path.set_points_as_corners([xy(t, x, amount*profile(t))
                                        for t in np.linspace(-2.7, 2.7, 161)])
            return path

        for t in range(-2, 3):
            self.add(line(xy(t, -5.6), xy(t, 5.6), grid, 1.8))
        for x in (-4, -2, 0, 2, 4):
            self.add(line(xy(-2.85, x), xy(2.85, x), grid, 1.8))

        self.add(label("One strand bends. One stays fixed.", 0, 3.12, 37, pale))
        self.add(label("x = +4", 5.53, 1.14, 25, cyan),
                 label("x = −4", 4.42, -1.36, 25, amber))
        first, second = curve(4, 0, cyan), curve(-4, 0, amber)
        start, end = xy(0, 4), xy(0, 4, .91)
        dot = m.Dot(start, radius=.077, color=pale)
        self.add(first, second, dot)
        self.add(label("Boundary geometry at y = 0", 0, -2.62, 27, pale),
                 label("The bend is enlarged for display. Field values are omitted.", 0, -3.16, 23, muted))
        self.wait(1.25)
        self.play(m.Transform(first, curve(4, .91, cyan)),
                  m.Transform(dot, m.Dot(end, radius=.077, color=pale)), run_time=2.4)
        self.wait(2.4)
        self.play(m.Transform(first, curve(4, 0, cyan)),
                  m.Transform(dot, m.Dot(start, radius=.077, color=pale)), run_time=1.5)
        self.wait(.75)
