"""Rational checks of the strict scalar inequalities in the tail proof.
No sampling of large indices. The monotone reductions are in the proof.
"""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

M, J = 1 << 33, 45000
T, start = F(1,M), J-19
B = T*J**3
step, high = F('1.02'), F('1.0201')
a, eta = F('.12'), F('.00135')
b = 1-a
A, C = F('2.55'), F('1.90')
checks = {}


def lt(label, x, y):
    assert x < y, (label, x, y)
    checks[label] = (x,y)


def root_bound(x, k, digits=24):
    """Upper rational enclosure of the positive kth root."""
    den = 10**digits
    u = x.numerator*den**k//x.denominator
    low, high = 0, 1 << ((u.bit_length()+k-1)//k)
    while high-low>1:
        m = (high+low)//2
        if m**k<=u:
            low = m
        else:
            high = m
    assert F(low,den)**k <= x < F(high,den)**k
    return F(high,den)


def verify():
    # Geometry, stage range, and number capacities
    lt('min_bin',2047, 3*M//J-2)
    lt('N_j',B,48*(5*J+13-F(1,J)))
    lt('width_fit',B,9*start**2)
    lt('max_relative_gap',F(60,start),eta)
    lt('support_multiplier',60*F(J,start)**4,F('60.11'))
    lt('power_coefficient',F(60,J)*F(start+20,start)**4,F('.00134'))
    lt('old_new_separation',F(J+16,J)**3,F('60.4')/F('60.11'))
    lt('stage_upper',step+F(1,start),high)
    lt('delayed_split',b*high**6,1)
    lt('bin_extra',8,F('0.02')*1024)
    # Fractional principal profile
    lt('separate_shifted_intervals',B,48*(J+1))
    lt('count_width',F(J,start)**3*F(J+16,J)**6,F('1.004'))
    lt('width_ratio',F(J,start)**3,F('1.002'))
    lt('x_over_z',F('.9989'),F(J,J+16)**3)
    lt('Delta_over_xL',(F(J+16,J)**3-1)*(J+15)/48,F('1.0007'))
    lt('support_end',F(J+1,J)**4,F('1.0001'))
    mean = F('1.004')*F('1.0007')*(F('60.11')*F('1.0001')-9*F('.9989'))/64
    lt('principal_mean',mean,F('.803'))
    lt('ell0_cubed',J**4,9*770000**3)
    integer = F('1.002')*T*J/32*F(J,J-1)**2*F(770015,48)
    lt('discrete_endpoint',integer,F('.0027'))
    lt('stage_series_coeff',(high*F(J,start))**3,F('1.065'))
    rounded = 58*F('1.002')*16*F('1.065')*T/(1-step**-3)*F(770015,48)
    lt('assignment_rounding',rounded,F('.0322'))
    lt('principal_total',F('.803')+F('.0027')+F('.0322'),F('.84'))
    # End-piece potential
    lt('integral_n_ge_3',3**2,(3-F('.45'))*(3+F('.55')))
    lt('integral_k1',1/F('1.56'),F(1,4)+1/F('2.55'))
    lt('fractional_part',F('.56')*b*b/(1-2*a),F('.58'))
    charge = F('2.64')
    lt('cost_coefficient',2*F('1.0007')/(1-2*a),charge)
    loss = (A+F('.58')*C)/20+2*eta*(A+C)
    assert loss == F('.194615')
    lt('potential_0',loss,A-charge*b)
    lt('potential_1',F('.230'),F('.42')*C-charge**2*(1-2*a)/(4*A)-A*a*a/(1-2*a))
    lt('potential_final',loss,F('.230'))
    rho = 8*16*20*T/48*F(J**3,start**2)*(1+F(15,J))*root_bound(1/a,3)/(1-step**-2)
    sigma = 8*(A+C)*B/(2*(start-1)**2*(1-step**-2))
    lt('split_width_rounding',rho,F('.0147'))
    lt('split_potential_rounding',sigma,F('.0025'))
    # Reserving P
    sqT = root_bound(T,2)
    U0 = F('.8')*root_bound(3*T/J,2)
    lt('column_ceiling',F('.98')*(1+2*root_bound(F(3,J),2)),1)
    lt('column_wider_than_tile',(F(J,start)**3*T)**2,F('.98')**2*F('.8')**2*3*T/J)
    lt('P_area_series_coeff',F(J,start)**3/(1-T*F(J,start)**3),F('1.003'))
    sqrt2 = root_bound(F(2),2)
    # 1/(sqrt(2)-1) = sqrt(2)+1.
    heights = (F('.55')+F('1.003')*(sqrt2+1)/2)*root_bound(T*J/3,2)/(F('.98')*F('.8'))
    lt('column_cuts',heights,F('.00297'))
    lt('partial_shelves',U0*(sqrt2*start+2),F('.00449'))
    lt('P_long',F('.00297')+F('.00449')+2*sqT,F('.0075'))
    lt('P_short',F('.00297')+2*sqT,F('.003'))
    lt('new_gap_heights',F('.00134')*(3+T),F('.00403'))
    lt('width_loss_coefficient',F(60,J)*F(J+1,J),eta)
    lt('new_gap_extra',eta*root_bound(F('.00134'),3)*(F(9,4)+T),F('.00046'))
    lt('new_gap_long',F('.00403')+F('.00046'),F('.0045'))
    R = F('.010')+F('.0075')+F('.0045')
    S = F('.006')+F('.003')+F('.0041')
    assert R == F('.022')
    assert S==F('.0131')
    lt('shifted_windows',F('.84'),F('.87'))
    assert F('.87')+A*R+C*S+F('.0172') == F('.96819')
    lt('load',F('.96819'),F('.98'))
    lt('starvation_upper',F('.98')*(1+F(48,J)),F('.982'))
    lt('starvation_lower',F('.998'),F(start,start+20)**3)
    lt('tail_start',M+1,F((J+1)**3,1)/B)
    return checks


if __name__=='__main__':
    for name, (x,y) in verify().items():
        print(f'{name:31s} {float(x):.10g} < {float(y):.10g}')
    print(f'Checked {len(checks)} strict inequalities with exact arithmetic.')
