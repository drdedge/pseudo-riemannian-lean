"""Algebra and independent numerical checks for the charged form threshold in Paper C, Theorem 7. Run python -I -B <file>."""
import csv
import site
from pathlib import Path

site.addsitedir(site.getusersitepackages())
import mpmath as mp
import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent


def check(x):
    y = sp.simplify(sp.expand(x))
    if y != 0:
        raise AssertionError(y)


def symbolic():
    r, y, u, beta = sp.symbols("r y u beta", real=True)
    S = r*r + y*y
    z = r + sp.I*y
    W = (1+sp.I*beta)*(z-u)**2*z**4
    X, Y = sp.expand_complex(W).as_real_imag()
    h = 6*X/S**2-u**2
    V = 8*h/S**3
    # Derivative identities with D = |z-u|^2, C and T polar factors.
    D = (r-u)**2+y*y
    C = X/(S**2*D)
    T = Y/(S**2*D)
    assert sp.cancel(h.diff(r)-12*((r-u)*C+y*(1+2*D/S)*T)) == 0
    assert sp.cancel(h.diff(y)-12*(y*C-(r-u+2*r*D/S)*T)) == 0
    # Horizon identity and the motion of the horizon, u = q^2 fixed.
    uh = 2*r-S
    A, B = r-uh-2*y*y, y*(2*r-1)
    hp = 6*(A*A-B*B-2*beta*A*B)-uh**2
    assert sp.cancel(h.subs(u, uh)-hp) == 0
    assert sp.cancel((h.diff(y)-y/(r-1)*h.diff(r)).subs(u, uh)
                     - (hp.diff(y)-y/(r-1)*hp.diff(r))) == 0

    # Kerr: at the zero cos(phase)=0, T=sqrt(1+beta^2)=m.
    a, c, m = sp.symbols("a c m", positive=True)
    R = 1+c
    P, N = 288*m*a/(2*R)**3, 288*m*R/(2*R)**3
    b = N+a*P/c
    check(b.subs(a, sp.sqrt(1-c*c))-36*m/(R**2*c))
    check((sp.sqrt(2*c*P)+sp.sqrt(2*a*N))**2/(36*m/(R**2*c))**2
          - a*c**2*R**2/(18*m)*(1+sp.sqrt(c/R))**2)

    # RN Taylor coefficients of -V(r_+(q,chi),chi), eps=q/q0-1.
    s = sp.sqrt(6)
    tau, u0 = (s-1)/5, (18+2*s)/25
    r0 = 1+tau
    sub = {u:u0, y:0, r:r0}
    def at(e):
        return sp.radsimp(sp.cancel(e.subs(y, 0)).subs(sub)).expand()
    P0 = at(V.diff(r))
    H = u0/tau*P0-2*u0*at(V.diff(u))
    L = -at(V.diff(y, beta))
    J = -at(V.diff(y, 2))/2
    F = J+P0/(2*tau)
    check(at(V))
    check(P0-96*tau/r0**5)
    check(H-(2+s)*r0*P0)
    check(L-P0*(1+2*tau))
    check(J-48*(1+8*tau+8*tau**2)/r0**6)
    check(2*tau*P0/H**2 - 1/(4*(96+6*s)))
    print("Symbolic checks passed. RN coefficients P0,H,L,J,F:")
    print(*[float(e) for e in (P0,H,L,J,F)])
    print("RN constants: charge, (1-q/q0)*C at beta=0, beta^2*C at fixed beta>0")
    print(*[float(e) for e in (2*tau*P0/H**2, tau*P0/(2*F*H), 2*tau*P0/L**2)])


mp.mp.dps = 80
s = mp.sqrt(6)
tau = (s-1)/5
q0 = mp.sqrt(18+2*s)/5
rn = 1/(4*(96+6*s))


def sharp(charge, mixing):
    q, beta = mp.mpf(str(charge)), abs(mp.mpf(str(mixing)))
    u = q*q
    def R(a):
        return 1+mp.sqrt(1-u-a*a)
    def U(r, y):
        z = mp.mpc(r,y)
        S = r*r+y*y
        return (48*mp.re((1+1j*beta)*(z-u)**2*z**4)-8*u*u*S*S)/S**5
    def pole(a):
        return U(R(a), a)
    # Onset bracket from A=B, or earlier if the phase reaches pi/2.
    def phase(alpha):
        return 2*(alpha+mp.atan2(mp.sqrt(1-u)*mp.sin(alpha),
                    1+mp.sqrt(1-u)*mp.cos(alpha)))+mp.atan(beta)-mp.pi/2
    hi = mp.sqrt(1-u)*mp.sin(mp.findroot(phase, (0,mp.pi/4)))
    t = hi if q == 0 else mp.findroot(pole, (0,hi), solver="bisect", maxsteps=310)
    r = R(t)
    S = r*r+t*t
    D = (r-u)**2+t*t
    T = mp.sqrt(1+beta**2-u**4/(36*D**2))
    B = u*u/(6*D)
    P = 96*((r-u)*B+t*(1+2*D/S)*T)/S**3
    N = 96*((r-u+2*r*D/S)*T-t*B)/S**3
    k = 2*(r-1)
    b = N+2*t*P/k
    assert min(P,N,b) > 0
    assert max(abs(pole(t)), abs(P-mp.diff(lambda x:U(x,t),r)),
               abs(N+mp.diff(lambda x:U(r,x),t)), abs(b+mp.diff(pole,t))) < mp.mpf('1e-48')
    return t, (mp.sqrt(k*P)+mp.sqrt(2*t*N))**2/b**2


def limits():
    for beta in (0,.1,1,10):
        alpha = mp.pi/6-mp.atan(mp.mpf(str(beta)))/3
        c = mp.cos(alpha)
        t, C = sharp(0,beta)
        assert abs(t-mp.sin(alpha)) < 1e-50
        assert abs(C-mp.sin(alpha)*c**2*(1+c)**2*(1+mp.sqrt(c/(1+c)))**2
                   /(18*mp.sqrt(1+mp.mpf(str(beta))**2))) < 1e-50
    P = 96*tau/(1+tau)**5
    H, L = (2+s)*(1+tau)*P, P*(1+2*tau)
    F = P/(2*tau)+48*(1+8*tau+8*tau**2)/(1+tau)**6
    print("Endpoint check, v=1-q/q0, beta, C*(L^2 beta^2+4FH v)/(2 tau P)")
    for v in map(mp.mpf, ('1e-4','1e-8','1e-16','1e-24')):
        for beta in (0, mp.sqrt(v), 1):
            t, C = sharp(q0*(1-v),beta)
            ratio = C*(L**2*beta**2+4*F*H*v)/(2*tau*P)
            print(float(v),float(beta),float(ratio))
            assert abs(ratio-1) < 30*mp.sqrt(v)


def fem():
    with (HERE/'checkpoint_fem.csv').open() as f:
        saved = list(csv.DictReader(f))
    with (HERE/'mixed_fem.csv').open() as f:
        extra = list(csv.DictReader(f))
    print("path q beta t C fit1 fit2 fine-minus-C")
    for q,beta in ((.3,0),(.6,0),(.6,1),(.9,.2),(None,0)):
        t, C = (0,rn) if q is None else sharp(q,beta)
        fits = []
        for level in ('1','2'):
            if q is None or beta:
                rows = [(float(r['increment']),float(r['scaled'])) for r in extra
                        if r['level']==level and ((q is None and r['path']=='RN') or
                        (float(r['q'])==q and float(r['beta'])==beta))]
            else:
                rows = [(float(r['delta']),float(r['delta2_eta'])) for r in saved
                        if r['level']==level and float(r['q'])==q]
            assert len(rows)>=6
            x, y = np.array(sorted(rows)[:6]).T
            fits.append(float(np.polynomial.Polynomial.fit(x, y, 3)(0)))
        print("RN" if q is None else "spin", q,beta,float(t),float(C),*fits,fits[1]-float(C))
        assert abs(fits[1]/float(C)-1)<1e-6


if __name__=="__main__":
    symbolic()
    limits()
    fem()
