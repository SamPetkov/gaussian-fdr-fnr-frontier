"""Rational check of the supporting-line witness in Hexagon 2611.00659v1."""

from fractions import Fraction as Q
from math import factorial


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def lower_atan(x):
    """First two terms of the alternating series, for 0 < x < 1."""
    require(0 < x < 1, "arctangent argument")
    return x - x**3 / 3


def main():
    pi1, mu, rho, kappa = Q(1, 4), Q(2), Q(1, 2), Q(2, 5)
    pi0 = 1 - pi1
    require(mu**2 / (1 - rho) == 8, "effective signal squared")

    # atan(1/2) + atan(1/3) = pi/4 by the tangent addition formula.
    pi_lower = 4 * (lower_atan(Q(1, 2)) + lower_atan(Q(1, 3)))
    e_lower = sum(Q(1, factorial(j)) for j in range(6))
    require(pi_lower > Q(49, 16) and e_lower > Q(19, 7), "constant bounds")

    # Mills gives eta = P(Z >= sqrt(2)) < 1 / (2 e sqrt(pi)).
    # Verify the upper bound by squaring positive quantities.
    eta_upper = Q(1, 9)
    require(4 * e_lower**2 * pi_lower * eta_upper**2 > 1, "tail bound")

    # Symmetry at t = a/2. Each fraction is increasing as eta increases.
    q_upper = pi0 * eta_upper / (pi0 * eta_upper + pi1 * (1 - eta_upper))
    r_upper = pi1 * eta_upper / (pi1 * eta_upper + pi0 * (1 - eta_upper))
    require(q_upper == Q(3, 11) < Q(1, 3), "false discovery ratio")
    require(r_upper == Q(1, 25), "false nondiscovery ratio")
    cost = r_upper + kappa * q_upper
    published = Q(1, 25) + kappa / 3
    endpoint = min(pi1, kappa * pi0)
    require(cost == Q(41, 275) < published == Q(13, 75), "weighted cost")
    require(endpoint - published == Q(23, 300), "endpoint comparison")
    print(f"q < {q_upper}, r < {r_upper}, H < {cost} < {published}")
    print(f"Smaller endpoint = {endpoint}, endpoint minus H > {endpoint-cost}")


if __name__ == "__main__":
    main()
