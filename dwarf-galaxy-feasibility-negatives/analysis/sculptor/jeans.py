"""Oblate cylindrical Jeans model. Distances in pc, masses in Msun, velocities in km/s."""
import numpy as np
from scipy.integrate import cumulative_simpson
from scipy.interpolate import RegularGridInterpolator
from numpy.polynomial.legendre import leggauss

G = 4.30091727e-3
D = 85800.
PA = np.deg2rad(95.4)
QOBS = 0.728
A = D * np.tan(np.deg2rad(11.12/60))
MSTAR = 8.08e6

def sky(ra, dec):
    """Orthographic projection with x along the published major axis."""
    dec0 = np.deg2rad(-33.71504)
    da = np.deg2rad(ra - 15.02328)
    de = np.deg2rad(dec)
    east = D*np.cos(de)*np.sin(da)
    north = D*(np.cos(dec0)*np.sin(de)-np.sin(dec0)*np.cos(de)*np.cos(da))
    return np.array([np.sin(PA)*east+np.cos(PA)*north,-np.cos(PA)*east+np.sin(PA)*north])

class Geometry:
    def __init__(self, xy, cosi, ngrid=250, nlos=32, qobs=QOBS):
        self.c = cosi
        self.s = np.sqrt(1-cosi**2)
        self.q = np.sqrt((qobs**2-cosi**2)/(1-cosi**2))
        self.grid = np.expm1(np.linspace(0, np.log1p(2e6/5), ngrid))*5
        self.R, self.z = np.meshgrid(self.grid, self.grid, indexing='ij', sparse=True)
        self.nu = (1+(self.R**2+(self.z/self.q)**2)/A**2)**-2.5
        # Conditional Plummer LOS coordinate with density proportional to cos(theta)^3
        x, y = xy[:,:,None]
        h = self.s**2 + self.c**2/self.q**2
        mid = y*self.s*self.c*(1/self.q**2-1)/h
        width = np.sqrt((A**2+x*x+(y/qobs)**2)/h)
        t, w = leggauss(nlos)
        theta = t*np.pi/2
        self.w = w*np.cos(theta)**3
        self.w /= self.w.sum()
        los = mid + width*np.tan(theta)
        Y = y*self.c + los*self.s
        Z = -y*self.s + los*self.c
        r = np.hypot(x,Y)
        self.xy = np.stack([np.log1p(r/5),np.log1p(abs(Z)/5)],axis=-1)
        self.cos = x/np.maximum(r,1.e-16)
        self.sin = Y/np.maximum(r,1.e-16)

    def star_force(self):
        """Positive potential gradients of a density stratified on oblate homeoids."""
        nodes, weights = leggauss(56)
        fr = np.zeros_like(self.nu)
        fz = np.zeros_like(self.nu)
        dfz = np.zeros_like(self.nu)
        for t, w in zip((nodes+1)/2, weights/2):
            f = 1-(1-self.q**2)*t*t
            m2 = t*t*(self.R**2+self.z**2/f)
            factor = 3*G*MSTAR/A**3*w*t*t/np.sqrt(f)*(1+m2/A**2)**-2.5
            fr += factor*self.R
            vertical = factor*self.z/f
            fz += vertical
            dfz += vertical*(-5*t*t*self.R**2/(A**2+m2))
        return fr, fz, dfz

    def dark_force(self, rs, gamma):
        r = np.maximum(np.hypot(self.R,self.z), 1.e-12)
        enclosed = 1.e7*((r/(r+rs))/(300/(300+rs)))**(3-gamma)
        accel = G*enclosed/r**3
        fz = accel*self.z
        slope = (3-gamma)*rs/(r+rs)
        return accel*self.R, fz, fz*(slope-3)*(self.R/r)**2

    def project(self, force):
        fr, fz, dfz = force
        def integral(f):
            return cumulative_simpson((self.nu*f)[:,::-1], x=-self.grid[::-1], axis=1, initial=0)[:,::-1]/self.nu
        vz = integral(fz)
        dlognu = -5*self.R**2/(A**2+self.R**2+(self.z/self.q)**2)
        grad = integral(fz*dlognu + dfz)
        radial_force = self.R*fr
        grid = np.log1p(self.grid/5)
        f = RegularGridInterpolator((grid,grid),np.stack([vz,grad,radial_force],axis=-1))
        Z, grad_p, F = f(self.xy).transpose(2,0,1)
        # V_phi^2 = b*(Z + grad_p) + F. For zero streaming these are dispersions.
        terms = []
        for b in (0.,1.):
            delta = b*grad_p + F
            XX = b*Z + delta*self.sin**2
            YY = b*Z + delta*self.cos**2
            XY = -delta*self.sin*self.cos
            tensors = np.array([self.s**2*YY+self.c**2*Z, XX,
                                self.c**2*YY+self.s**2*Z, self.c*XY])
            terms.append(tensors @ self.w)
        # Check non-negative intrinsic moments across the luminous volume.
        ix = (self.grid<=10*A)
        phi0 = radial_force[np.ix_(ix,ix)]
        phi1 = (vz+grad)[np.ix_(ix,ix)]
        return np.array([terms[0],terms[1]-terms[0]]), np.array([phi0,phi1])

def rotate_to_sky(major, minor, cross):
    a,b=np.sin(PA),np.cos(PA)
    return np.array([a*a*major+b*b*minor-2*a*b*cross,
                     b*b*major+a*a*minor+2*a*b*cross,
                     a*b*(major-minor)+(a*a-b*b)*cross])
