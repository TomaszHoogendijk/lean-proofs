"""Name table for the four-slope walk certificates: every linear form used, as an
integer vector over the coordinates A, U, V, W, Z2, ..., Z7 (indices 0..9)."""
BASIS = ['A','U','V','W','Z2','Z3','Z4','Z5','Z6','Z7']
def unit(i): return tuple(int(j==i) for j in range(10))
def comb(d):
    out=[0]*10
    for k,m in d.items():
        for i,x in enumerate(VEC[k]): out[i]+=m*x
    return tuple(out)
VEC={b:unit(i) for i,b in enumerate(BASIS)}
def state(i): return 'V' if i==0 else ('W' if i==1 else 'Z%d'%i)
VEC['B']=comb({'A':1,'V':2,'W':-2})
VEC['L']=comb({'A':1,'V':1,'W':-1})
VEC['J']=comb({'A':1,'U':1})
VEC['K']=comb({'B':1,'W':1})
VEC['Z']=comb({'A':1,'V':2})
VEC['T1']=comb({'A':1,'V':1})
for j in range(1,8):
    VEC['I%d'%j]=comb({state(j):1,state(j-1):-1})
    VEC['D%d'%j]=comb({state(j):1,'V':-1})
for j in range(2,8):
    VEC['T%d'%j]=comb({state(j):1,'I1':-1})
VEC['R']=comb({'V':1,'W':-1})
VEC['P']=comb({'Z2':1,'W':-1})
VEC['O']=comb({'L':1,'P':1})
VEC['E']=comb({'V':1,'P':-1})
for j in range(2,8):
    VEC['D%dtail'%j]=comb({state(j):1,'W':-1})
for j in range(3,8):
    VEC['D%dafter2'%j]=comb({state(j):1,'Z2':-1})
    VEC['M%d'%j]=comb({state(j):1,'R':1,'P':-1})
NAMES=list(VEC)
IDX={n:i for i,n in enumerate(NAMES)}
def lean_name(n): return 'n'+n
