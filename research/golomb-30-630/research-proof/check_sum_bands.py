"""Exact integer replay of the fixed-sum/conditional-rank relaxation obstruction."""
from itertools import accumulate, combinations, combinations_with_replacement

marks=(0,1,4,10,28,65,100,129,151,172,191,218,245,268,296,321,345,367,404,427,448,469,493,518,547,589,615,623,628,630)
end={0,1,2,3,26,27,28,29}
pairs=list(combinations(range(30),2))
sums=list(combinations_with_replacement(range(30),2))
fixed_d={marks[j]-marks[i] for i,j in pairs if {i,j}<=end}
fixed_s={marks[j]+marks[i] for i,j in sums if {i,j}<=end}
other_d=sorted(marks[j]-marks[i] for i,j in pairs if not {i,j}<=end)
other_s={marks[i]+marks[j] for i,j in sums if not {i,j}<=end}
allowed=[v for v in range(1,631) if v not in fixed_d]
assert all(a<b for a,b in zip(marks,marks[1:]))
assert len(fixed_d)==28 and len(fixed_s)==36
assert not fixed_d.intersection(other_d) and not fixed_s.intersection(other_s)
assert all(a>=b for a,b in zip(accumulate(other_d),accumulate(allowed)))
print(f'All {len(other_d)} conditional rank prefix inequalities pass. All fixed difference and sum avoidances pass.')
print(len(set(other_d)|fixed_d), 'distinct positive distances; not a Golomb ruler.')
