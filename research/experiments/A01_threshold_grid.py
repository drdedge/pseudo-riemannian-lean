import math, random
def negative_somewhere(chi, beta, n=400):
    M=1.0; a=chi; rp=M+math.sqrt(max(M*M-a*a,0))
    best=1e9
    for i in range(n+1):
        r=rp*(1+3*i/n)
        for j in range(n+1):
            y=a*(-1+2*j/n)
            z=complex(r,y)**6*(1+1j*beta)
            best=min(best,z.real/abs(complex(r,y))**6)
    return best<-1e-12
def crit(beta): return math.sin(math.pi/6-math.atan(abs(beta))/3)
bad=0
for _ in range(300):
    beta=random.uniform(-6,6); c=crit(beta)
    for chi in (c*0.97, min(c*1.03,1.0)):
        exp = chi>c
        if negative_somewhere(chi,beta,120)!=exp: bad+=1; print("mismatch",beta,chi,c)
print("mismatches",bad, crit(0), crit(1))
