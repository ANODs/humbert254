"""Experimental fixed-width encoding of a Tier-3 projection and a solution index."""
def size(p):
    if type(p) is not int or p < 3:
        raise ValueError("invalid field size")
    return ((128*p**6-1).bit_length()+7)//8

def pack(p, xyz, tag):
    width = size(p)
    if type(tag) is not int or not 0 <= tag < 128:
        raise ValueError("tag outside 0..127")
    if len(xyz)!=3 or any(len(pair)!=2 for pair in xyz):
        raise ValueError("expected three pairs")
    digits = [c for pair in xyz for c in pair]
    v = tag
    for c in reversed(digits):
        if type(c) is not int or not 0 <= c < p:
            raise ValueError("invalid field digit")
        v = v*p+c
    return v.to_bytes(width,'little')

def unpack(p, data):
    if not isinstance(data,bytes) or len(data)!=size(p):
        raise ValueError("noncanonical length")
    v = int.from_bytes(data,'little')
    if v>=128*p**6:
        raise ValueError("noncanonical value")
    digits=[]
    for _ in range(6):
        v,c=divmod(v,p)
        digits.append(c)
    return tuple(zip(digits[::2],digits[1::2])),v

def select(candidates, tag):
    # Sort lexicographically by ordinary canonical components, with duplicates removed.
    pts=sorted(set(candidates))
    if type(tag) is not int or len(pts)>128 or not 0<=tag<len(pts):
        raise ValueError("ambiguous or unavailable index")
    return pts[tag]
