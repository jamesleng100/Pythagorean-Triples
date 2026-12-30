from test2 import *
L=pickle.load(open('r2.pkl','rb'))
ids=[0,1,2,3,4,5,11,12,13,14]
print(len(L));print([(i,f.degree()) for i,f in enumerate(L)])
G=get([L[i] for i in ids])
print(G.factor_list())
H=[L[i].exquo(G) for i in ids]
t1,t2,t3,t4,t5,t6,t7,t8,t9,t10=H
H=[t1+t4+t10,t2+t3+t6+t9,t1+t2+t7,t3+t5+t8,t1+t3+t10+t9,t1+t5+t7+t9,t6+t8+t10]
print(get(H).degree())
print(bad(H))
