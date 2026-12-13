import json, random
from pathlib import Path
from point_wire import pack, unpack, size, select
from layout import pack_body, unpack_body, body_size, encode_example, decode_example
if not __debug__: raise RuntimeError("Enable assertions")
rng=random.Random(741217)
profiles=[("P130_C11",11*2**126-1,67,98,94),("P194_C19",19*2**189-1,99,146,130)]
def bad(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError("invalid encoding accepted")
for name,p,e,w,n in profiles:
    assert size(p)==w and body_size(e)==n
    for i in range(10000):
        coords=tuple((rng.randrange(p),rng.randrange(p)) for _ in range(3))
        tag=i%128
        if i<2:
            coords=(((p-1)*i,)*2,)*3
            tag=127*i
        matrix=tuple(rng.randrange(1<<(e+1)) for _ in range(9))
        path=(i%9,)+tuple(rng.randrange(8) for _ in range(42))
        header=((i%128)<<1) | int(path[0]==8)
        obj=((coords,tag),(header,matrix,path))
        data=encode_example(p,e,*obj)
        assert len(data)==w+n and decode_example(p,e,data)==obj
        assert data[:w]==(tag*p**6+sum(a*p**j for j,a in enumerate(sum(coords,())))).to_bytes(w,'little')
    bad(unpack,p,(128*p**6).to_bytes(w,'little'))
    bad(unpack,p,bytes(w+1))
    bad(pack,p,coords,128)
    bad(pack,p,((p,0),(0,0),(0,0)),0)
    bad(select,[(0,)],1)
    bad(unpack_body,e,(1<<(8*n-1)).to_bytes(n,'little'))
    bad(unpack_body,e,(1+(1<<(8+9*(e+1)))).to_bytes(n,'little'))
    print(name,"10000 synthetic round trips, boundary checks OK, bytes",w,w+n,2*w+n)
    trace=Path(__file__).with_name(name+".jsonl")
    if trace.exists():
        records=[json.loads(line) for line in trace.read_text().splitlines()]
        assert len(records)==3
        for row in records:
            data=bytes.fromhex(row["wire"])
            coords,tag=unpack(p,data)
            assert pack(p,coords,tag)==data and row["tag"]==tag and row["match"] and row["profile"]==name
        print(name,"3 logged point encodings checked")
