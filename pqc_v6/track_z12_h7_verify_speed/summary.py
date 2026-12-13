"""Recompute the median from individual samples. Uses only Python's standard library."""
import csv
import re
import statistics
import sys
from pathlib import Path

directory = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent/'logs'
out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow(('run', 'profile', 'mode', 'count', 'median_ms','min_ms','max_ms','speedup_vs_z8_z9_same_tier'))
original = {}
for run in ('bench', 'fast', 'basis', 'compact'):
    s = (directory / (run+'.log')).read_text()
    if run == 'compact':
        assert 'Z11 replay OK' in s
    else:
        assert 'COMPLETED CLEANLY' in s and s.count('BYTE-EXACT=true') == 6
    groups = {}
    for line in s.splitlines():
        if line.startswith('SAMPLE '):
            match = re.fullmatch(r'SAMPLE (\S+)(?: \([^)]+\))? (\w+) ([\d.]+)(?: factor=[01] n_van=784)?',line)
            assert match, line
            profile, mode, ms = match.groups()
            groups.setdefault((profile,mode),[]).append(float(ms))
    assert len(groups) == 8
    for (profile,mode), values in sorted(groups.items()):
        assert len(values)==5
        med = statistics.median(values)
        if run == 'bench':
            original[profile,mode] = med
        ratio = '' if run == 'compact' else f'{original[profile,mode]/med:.3f}'
        out.writerow([run,profile,mode,len(values),f'{med:.3f}',f'{min(values):.3f}',f'{max(values):.3f}',ratio])
