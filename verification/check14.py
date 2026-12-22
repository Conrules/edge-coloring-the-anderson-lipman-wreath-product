"""Check the supplied example and the closed formula independently of the solver."""
import json
from pathlib import Path
from itertools import combinations

doc = json.loads(Path(__file__).with_name("example14.json").read_text(encoding="utf-8"))
assert doc['D'] == 9 and doc['order_G'] == 2 and doc['order_H'] == 7
supplied = {(u, v): c for u, v, c in doc['product_edges']}
assert len(supplied) == len(doc['product_edges']) == 63
formula = {}
for u, v in combinations(range(14), 2):
    g, x = divmod(u, 7)
    h, y = divmod(v, 7)
    if g == h:
        if (x, y) in [(3, 5), (4, 6)]:
            continue
        colour = (4 * (x + y)) % 7
    elif (x < 3) != (y < 3):
        continue
    elif x == y:
        colour = x
    elif abs(x - y) == 2 and x >= 3:
        colour = (4 * (x + y)) % 7
    else:
        s = 3 if x < 3 else 4
        assert (y-x) % s in (1, s-1)
        colour = 7 if (y-x) % s == 1 else 8
    formula[u, v] = 1 + colour
assert formula.keys() == supplied.keys()
for name, assignment in [('search', supplied), ('formula', formula)]:
    for x in range(14):
        assert sorted(c for edge, c in assignment.items() if x in edge) == list(range(1, 10))
    print(name, '63 edges, 9 perfect matchings on 14 vertices')
    for c in range(1, 10):
        print(c, ' '.join(f'{u}-{v}' for (u, v), d in assignment.items() if c == d))
