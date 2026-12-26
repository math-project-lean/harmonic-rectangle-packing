from rollgen import *
import struct
def gen(root):
    src=root/'raw'
    p,q,s,l=roll()
    write(src.parent/'channels'/'w4',p)
    write(src.parent/'channels'/'w5',q)
    with open(root/'roll.txt','w') as out:
        out.write(f'{N} {s[-1]}\n')
        for j,i in enumerate(range(0,N,8192)):
            end=min(i+8192,N)
            out.write(f'{j} {J+i} {end-i}\n')
            with open(src/f'W{j}','wb') as o:
                o.write(struct.pack('<Q',4))
                for arr in [p[i:end],q[i:end],s[i:end+16],l[i:end]]:
                    o.write(struct.pack('<Q',len(arr)*2))
                    o.write(b''.join(x.to_bytes(16,'little') for x in arr))
if __name__=='__main__':gen(base/(sys.argv[1] if len(sys.argv)>1 else 'proof'))

