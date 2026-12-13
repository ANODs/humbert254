"""Design experiment for encoding only. No signing or cryptographic checks."""
from point_wire import pack, unpack, size

def body_size(e):
    if type(e) is not int or not 1<=e<=512:
        raise ValueError("invalid exponent")
    return (8+9*(e+1)+43*3+7)//8

def pack_body(e, header, matrix, path):
    """Fixed profile exponent e. The caller must enforce the profile's e_off rule.
    Header mirrors Z3. The first path choice 8 uses the low header bit and a zero code.
    """
    n=body_size(e)
    if type(header) is not int or not 0<=header<=255:
        raise ValueError("bad header")
    if len(matrix)!=9 or any(type(c) is not int or not 0<=c<2**(e+1) for c in matrix):
        raise ValueError("matrix digits")
    if len(path)!=43 or any(type(c) is not int or not 0<=c<8+(j==0) for j,c in enumerate(path)):
        raise ValueError("path digits")
    if header&1 != (path[0]==8):
        raise ValueError("first step/header mismatch")
    v=header
    for j,c in enumerate(matrix):
        v |= c << (8+j*(e+1))
    for j,c in enumerate(path):
        v |= (c%8) << (8+9*(e+1)+3*j)
    return v.to_bytes(n,'little')

def unpack_body(e, data):
    if not isinstance(data,bytes) or len(data)!=body_size(e):
        raise ValueError("bad length")
    v=int.from_bytes(data,"little")
    hdr=v&255
    v >>= 8
    coeff=[]
    for _ in range(9):
        coeff.append(v%(1<<(e+1)))
        v >>= e+1
    digits=[]
    for _ in range(43):
        digits.append(v&7)
        v >>= 3
    if v!=0 or (hdr&1 and digits[0]):
        raise ValueError("noncanonical bits")
    if hdr&1:
        digits[0]=8
    return hdr,tuple(coeff),tuple(digits)

def encode_example(p,e,ratios_tag,matrix_path):
    """Signature layout example only. Public key is packed separately."""
    return pack(p,*ratios_tag)+pack_body(e,*matrix_path)

def decode_example(p,e,data):
    if type(data) is not bytes:
        raise ValueError("bad type")
    k=size(p)
    return unpack(p,data[:k]),unpack_body(e,data[k:])
