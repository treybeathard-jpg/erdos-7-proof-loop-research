#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Wide = unsigned __int128;
using Small = std::uint64_t;
constexpr Small scale = 10000000000000000ULL;

void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

std::string decimal(Wide value) {
    if (!value) return "0";
    std::string digits;
    for (; value; value /= 10) digits.push_back('0' + value % 10);
    std::reverse(digits.begin(), digits.end());
    return digits;
}

int main() {
    int width, stages, boundary;
    check(bool(std::cin >> width >> stages >> boundary), "invalid header");
    check(width > 0 && stages <= 40000 && boundary > 1 && boundary <= 40000, "size");
    std::vector<int> states(width);
    std::vector<int> index(boundary, -1);
    for (int i = 0; i < width; ++i) {
        check(bool(std::cin >> states[i]), "missing state");
        int n = states[i];
        check(n > 0 && n < boundary && (i == 0 || states[i-1] < n), "invalid state order");
        index[n] = i;
    }
    check(states[0] == 1, "missing unit state");
    std::vector<std::array<int,9>> successor(width);
    for (int i = 0; i < width; ++i) {
        for (int d = 1; d <= 9; ++d) {
            int x = states[i]*d;
            successor[i][d-1] = x < boundary ? index[x] : width;
            check(successor[i][d-1] >= 0, "grid not closed");
        }
    }
    std::vector<Wide> future(width+1), here(width+1);
    for (int s = 0; s < stages; ++s) {
        Small intercept, slope;
        check(bool(std::cin >> intercept >> slope), "missing stage coefficients");
        check(intercept <= 2*scale && slope <= scale, "charge outside magnitude guard");
        std::array<Small,9> weights;
        Small total = 0;
        for (auto& w : weights) {
            check(bool(std::cin >> w) && w <= scale, "invalid mass bound");
            total += w;
        }
        check(scale <= total && total <= scale+9, "mass rounding range");
        for (int i = 0; i < width; ++i) {
            Wide acc = 0;
            for (int d = 0; d < 9; ++d) acc += weights[d]*future[successor[i][d]];
            Wide term = Wide(slope)*states[i];
            here[i] = (acc+scale-1)/scale + (term < intercept ? intercept-term : 0);
            check(here[i] <= Wide(3)*s*scale+3*Wide(scale), "payoff outside overflow guard");
        }
        future.swap(here);
    }
    for (int i = 0; i < width; ++i) {
        check(i == 0 || future[i-1] >= future[i], "nonmonotone output");
        std::cout << states[i] << '\t' << decimal(future[i]) << '\n';
    }
}
