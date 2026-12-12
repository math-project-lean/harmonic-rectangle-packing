"""Exact check of the cuts, bin ledger, width profile and the numerical hypotheses.
This check does not replace running the large geometric replay.
"""
from pathlib import Path
from fractions import Fraction as F
import argparse, hashlib, json, lzma
from collections import deque

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

M, J, Q = 1 << 33, 45000, 1 << 112


def sha256(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def trace(folder):
    """Reconstruct the first 1999 tiles from the trace, without the heuristic."""
    free = {0: (F(1), F(1))}
    counter = 1
    lines = (folder / 'cuts.txt').read_text(encoding='ascii').splitlines()
    assert len(lines) == 1999
    for i, line in enumerate(lines, 1):
        loc, orientation, way = map(int, line.split())
        assert orientation in (0, 1) and way in (0, 1)
        w, h = F(1, i+orientation), F(1, i+1-orientation)
        a, b = free.pop(loc)
        assert a >= w and b >= h
        right = (a-w, b if way else h)
        above = (w if way else a, b-h)
        assert a*b == w*h + right[0]*right[1] + above[0]*above[1]
        for pair in (right, above):
            if min(pair) > 0:
                free[counter] = pair
                counter += 1
    assert sum(a*b for a, b in free.values()) == F(1, 2000)
    ordered = sorted(((a*b, min(a,b), max(a,b), k)
                      for k, (a,b) in free.items()), reverse=True)
    intervals = [tuple(map(int, s.split())) for s in
                 (folder / 'seed.txt').read_text(encoding='ascii').splitlines()]
    assert intervals[0] == (2000, len(ordered))
    assert intervals[1:] == [(int(a*Q), int(b*Q)) for _,a,b,_ in ordered]
    return len(ordered)


def data(folder):
    ledger = folder / 'bins.tsv'
    if ledger.is_file():
        return ledger.open('rt', encoding='ascii')
    return lzma.open(folder / 'bins.tsv.xz', 'rt', encoding='ascii')


def check(folder):
    seed_count = trace(folder)
    with data(folder) as stream:
        j0,m,nb,aw,ah,xl,xh,yl,yh = map(int, next(stream).split())
        assert (j0,m,nb) == (J,M,112)
        assert 0 < xl <= xh and 0 < yl <= yh and xl <= yl and xh <= yh
        assert 25*M*xl**2 >= 4*Q**2 and M*yh**2 <= 4*Q**2
        assert 20*M*xh*yh <= 11*Q**2
        assert 0 <= ah <= aw
        kprev = J-1
        raw = deque()
        total = 0
        cap = Q*48*87//100
        peak_at = None
        max_load = 0
        rows = bins = 0
        height = R = S = W = 0
        for line in stream:
            j,count,w,h,r,s = map(int, line.split())
            assert kprev < j < J*11 and count > 0
            kprev = j
            b = Q//M * J**3 // j**3
            blo = Q//M * J**3 // (j+1)**3
            assert 0 < count*blo < h <= count*b
            assert h > count*(Q//M * 604 // (10*J))
            assert 0 < h <= w and h <= r <= w and 0 <= s <= h
            while raw and raw[0][0] <= j-16:
                total -= raw.popleft()[1]
            raw.append((j,j*w))
            total += j*w
            if total>max_load:
                max_load,peak_at=total,j
            rows += count
            bins += 1
            R += r
            S += s
            W += w
            height += h

    RA = F(R+aw,Q)
    SA = F(S+ah,Q)
    assert max_load <= cap
    assert RA <= F(10,1000), RA
    assert SA <= F(6,1000), SA
    load = max(F(84,100), F(max_load,48*Q))+F('2.55')*(RA+F('.012'))+F('1.90')*(SA+F('.0071'))+F('.0172')
    assert load < F('.98')
    # Match all the printed bounds and the exact numerators in the manuscript.
    assert M*xl**2*10**12 > 664826**2*Q**2
    assert M*yh**2*10**12 < 665013**2*Q**2
    assert M*xh*yh*10**6 < 442118*Q**2
    assert max_load == 215906874954512904299078703712914998
    assert R+aw == 47376735818495903326169375202360
    assert S+ah == 26084501653342441860087214566081
    assert F(max_load,48*Q) < F('.866295')
    assert RA < F('.009125') and SA < F('.005024') and load < F('.960398')
    assert rows == 4793944137 and bins == 362948 and peak_at == 156075
    result = {
        'M': M,
        'tiles_placed': M-1,
        'J': J,
        'scale': Q,
        'seed_boxes': seed_count,
        'initial_candidate_rows': rows,
        'nonempty_bins': bins,
        'maximum_window_end': peak_at,
        'P_x_units': [xl, xh],
        'P_y_units': [yl, yh],
        'initial_auxiliary_units': [aw, ah],
        'W_H_R_S_units': [W, height, R, S],
        'window_sum_units': max_load,
        'F_max_upper': str(F(max_load,48*Q)),
        'R_A_upper': str(RA),
        'S_A_upper': str(SA),
        'combined_load_upper': str(load),
        'presentation_only': {
            'M_area_P_upper': float(F(M*xh*yh, Q*Q)),
            'sqrtM_x_P_lower': (M**.5)*xl/Q,
            'sqrtM_y_P_upper': (M**.5)*yh/Q,
            'R_A_upper': float(RA),
            'S_A_upper': float(SA),
            'F_max_upper': float(F(max_load,48*Q)),
            'combined_load_upper': float(load)
        },
        'sha256': {p: sha256(folder / p)
                   for p in ['seed.txt', 'coeff.txt', 'cuts.txt']},
        'scope': 'Exact seed trace and interface inequalities. Rebuild bins.tsv with check.cpp to check the geometry.'
    }
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('directory', type=Path, nargs='?', default=Path('.'))
    p.add_argument('--output', type=Path)
    p.add_argument('--compare', type=Path, help='Compare the integer quantities with a saved result')
    a = p.parse_args()
    result = check(a.directory)
    if a.compare:
        ref = json.loads(a.compare.read_text(encoding='utf-8'))
        both = [d.copy() for d in (result,ref)]
        for d in both:
            d.pop('presentation_only')
        assert both[0] == both[1], 'Different result'
    s = json.dumps(result, ensure_ascii=True, indent=2)
    if a.output:
        a.output.write_text(s+'\n', encoding='ascii', newline='\n')
    print(s)


if __name__ == '__main__':
    main()
