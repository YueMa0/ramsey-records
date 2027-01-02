"""The colourings of this package.

For each folder of modules: r and s, where the colouring has no red clique with r vertices and no blue
clique with s vertices, and the name of its files in GRAPHS.  To put in another colouring, change its
line, run `python3 tools/make_tables.py all`, and build.  A new folder also needs a library in
lakefile.toml.
"""
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GRAPHS = ROOT.parent / "graphs"
CELLS = {
    "R1113": (11, 13, "r11_13_1669"),
    "R1114": (11, 14, "r11_14_1747"),
    "R1115": (11, 15, "r11_15_1845"),
    "R1116": (11, 16, "r11_16_1956"),
    "R1213": (12, 13, "r12_13_1719"),
    "R1214": (12, 14, "r12_14_1815"),
    "R1215": (12, 15, "r12_15_1934"),
}

# For each r, the prime p of the Mathon graph M(p) and the number of vertices of the largest cliques of
# the Paley graph P_p.  The cliques of M(p) have at most one vertex more, in both colours.
PRIMES = {
    11: (797, 9),
    12: (797, 9),
}

# The constant red vertices are ordered by their number of blue neighbours, and then by these lists,
# which a short random search has found: they keep the parts of the blue searches small.
RED_ORDER = {
    "R1215": [1, 2, 4, 6, 3, 12, 11, 0, 5, 7, 8, 9, 13, 10],
}

# The constant blue vertices of these colourings are several copies of a cyclic group that acts on the
# graph: the number of copies.  (A Cayley graph on a product of cyclic groups is found by the script.)
ORBITS = {
    "R1116": 2,
}

# Where the construction comes from, for the docstrings of the modules Block and Main.
SOURCES = {
    "R1116": {
        "Block": "The graph is by Alexander Russell (https://github.com/AlexxRussell/ramsey-lower-bounds, MIT "
                 "license): a colouring without a red clique of 6 vertices and without a blue clique of 11, here with "
                 "the two colours exchanged.",
        "Main": "The graph on the constant blue vertices is by Alexander Russell "
                "(https://github.com/AlexxRussell/ramsey-lower-bounds, MIT license).  The rule by which the copies "
                "and the constant blue vertices are joined to each other is not new either: it is W. Mitchell's "
                "Twin-Partition Gluing (doi:10.5281/zenodo.25281523 and doi:10.5281/zenodo.25520949).",
    },
}


def files(name):
    """The graph file and the file with the labels."""
    graph = CELLS[name][2]
    return GRAPHS / f"{graph}.txt", GRAPHS / f"{graph}_labels.txt"


def size(name):
    """The number of vertices."""
    return len(files(name)[1].read_text(encoding="ascii").splitlines())
