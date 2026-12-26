import os,numpy as np,sys
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
def read(path,n,k):
    a=np.memmap('m_'+path,dtype='<u8',mode='r').reshape(-1,n,2)
    return a[:,k,:]
def group(data):
    a,b=data.T
    v=[a&(2**19-1), (a>>19)&(2**28-1), (a>>47) + ((b&((1<<24)-1))<<17), (b>>24)&(2**39-1)]
    m=np.zeros((410000,4),dtype='u8')
    np.add.at(m[:,0],v[0],1)
    for i in range(1,4):np.add.at(m[:,i],v[0],v[i])
    return m
if __name__=='__main__':
 sums=[]
 for i in range(2):
    t=0
    for path,n,k in [('line11',10,6),('line10',10,6),('line01',10,6),('line00',10,6),('top',9,6),('left',9,6),('bulk',8,5)]:
        t=t+group(read(path,n,k+i))
    print(i,len(t),t[:,0].sum(),t[:,0].nonzero()[0].shape,t.max(axis=0),t.argmax(axis=0),[int(x).bit_length() for x in t.max(axis=0)])
    print('count min',t[45000:,0].min(),'max spots',np.argsort(-t[:,0].astype('i8'))[:5])
    shifted=t[:,1:]
    bits=np.ceil(np.log2(shifted.astype('f8')+1)).astype('i8')
    print('sum max',bits.sum(axis=1).max(),np.count_nonzero(bits.sum(axis=1)>109),np.percentile(bits.sum(axis=1),[1,25,50,75,95,99,100]))
    t.tofile('agg'+str(i))
    sums.append(t)
 d=sums[0].astype('i8')-sums[1].astype('i8')
 print('prefix',d.cumsum(axis=0).max(axis=0),d.cumsum(axis=0).min(axis=0),d.cumsum(axis=0)[-1])
 print('gmax',sums[0][:,1:].cumsum(axis=0).max(axis=0))

