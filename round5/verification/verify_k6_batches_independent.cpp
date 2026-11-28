// Truly independent C++17 verifier for Project 0017 Round 5 k=6 batched certificates:
//   - Uses DIRECT 120-permutation S_5 expansion for BOTH per(A) and per(AA^T) (no Ryser formula!).
//   - Replays ALL 19/19 J_5-containing Latin 6-perm orbits (2,280 ordering cones, 7,448 leaves),
//     checking s^10 == 0, s^9 u_k == 0, s^8 u_k^2 > 0, and all 3,003 coeffs >= 0.
//   - Replays ALL 62/62 Batch 1 (|E(H)|=13) and ALL 977/977 Batch 2 (|E(H)|=14) FID orbits.
//   - Runs 2 negative controls: (1) constant 24 vs 625 rejected; (2) corrupted tree 'L' rejected.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace std;
using i128 = __int128_t;

static array<array<uint8_t, 5>, 120> PERMS;
static uint32_t MASK25[120];
static int IDX5[6][6][6][6][6];
static array<uint8_t, 6> MON5[252];
static int IDX10[11][11][11][11][11];
static array<uint8_t, 6> MON10[3003];
static int MUL55[252][252];
static i128 BINOM[11][11];
static const pair<int,int> EDGES[15] = {
    {0,1},{0,2},{0,3},{0,4},{0,5},
    {1,2},{1,3},{1,4},{1,5},
    {2,3},{2,4},{2,5},
    {3,4},{3,5},
    {4,5}
};

static int IDX2[6][6];
static int IDX4[5][5][5][5][5];
static int IDX6[7][7][7][7][7];
static int IDX8[9][9][9][9][9];
static vector<array<uint8_t, 6>> M2, M4, M6, M8;

static i128 gcd_128(i128 a, i128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) { i128 t = a % b; a = b; b = t; }
    return a;
}

static void reduce_poly_gcd(array<i128, 3003>& H) {
    i128 g = 0;
    for (int i = 0; i < 3003; ++i) {
        if (H[i] != 0) {
            g = gcd_128(g, H[i]);
            if (g == 1) return;
        }
    }
    if (g > 1) for (int i = 0; i < 3003; ++i) H[i] /= g;
}

static int bit_width_128(i128 x) {
    if (x < 0) x = -x;
    unsigned __int128 u = (unsigned __int128)x;
    int w = 0;
    while (u) { u >>= 1; ++w; }
    return w;
}

static void init_tables() {
    array<uint8_t, 5> p = {0, 1, 2, 3, 4};
    int idx = 0;
    do {
        PERMS[idx] = p;
        uint32_t m = 0;
        for (int i = 0; i < 5; ++i) m |= (1u << (i * 5 + p[i]));
        MASK25[idx] = m;
        ++idx;
    } while (next_permutation(p.begin(), p.end()));

    for (int i = 0; i <= 10; ++i) {
        BINOM[i][0] = BINOM[i][i] = 1;
        for (int j = 1; j < i; ++j) BINOM[i][j] = BINOM[i - 1][j - 1] + BINOM[i - 1][j];
    }

    int c5 = 0;
    for (int a=0;a<=5;++a) for (int b=0;b<=5-a;++b) for (int c=0;c<=5-a-b;++c)
    for (int d=0;d<=5-a-b-c;++d) for (int e=0;e<=5-a-b-c-d;++e) {
        IDX5[a][b][c][d][e] = c5;
        MON5[c5++] = {(uint8_t)a,(uint8_t)b,(uint8_t)c,(uint8_t)d,(uint8_t)e,(uint8_t)(5-a-b-c-d-e)};
    }
    int c10 = 0;
    for (int a=0;a<=10;++a) for (int b=0;b<=10-a;++b) for (int c=0;c<=10-a-b;++c)
    for (int d=0;d<=10-a-b-c;++d) for (int e=0;e<=10-a-b-c-d;++e) {
        IDX10[a][b][c][d][e] = c10;
        MON10[c10++] = {(uint8_t)a,(uint8_t)b,(uint8_t)c,(uint8_t)d,(uint8_t)e,(uint8_t)(10-a-b-c-d-e)};
    }
    for (int i=0;i<252;++i) for (int j=0;j<252;++j)
        MUL55[i][j] = IDX10[MON5[i][0]+MON5[j][0]][MON5[i][1]+MON5[j][1]][MON5[i][2]+MON5[j][2]][MON5[i][3]+MON5[j][3]][MON5[i][4]+MON5[j][4]];

    auto gen = [](int d, vector<array<uint8_t, 6>>& out) {
        for (int a=0;a<=d;++a) for (int b=0;b<=d-a;++b) for (int c=0;c<=d-a-b;++c)
        for (int e=0;e<=d-a-b-c;++e) for (int f=0;f<=d-a-b-c-e;++f)
            out.push_back({(uint8_t)a,(uint8_t)b,(uint8_t)c,(uint8_t)e,(uint8_t)f,(uint8_t)(d-a-b-c-e-f)});
    };
    gen(2, M2); gen(4, M4); gen(6, M6); gen(8, M8);
    for (int i=0;i<(int)M2.size();++i) {
        int p1=-1, p2=-1;
        for (int k=0;k<6;++k) { if (M2[i][k]==2) p1=p2=k; else if (M2[i][k]==1) { if (p1<0) p1=k; else p2=k; } }
        IDX2[p1][p2] = IDX2[p2][p1] = i;
    }
    for (int i=0;i<(int)M4.size();++i) IDX4[M4[i][0]][M4[i][1]][M4[i][2]][M4[i][3]][M4[i][4]] = i;
    for (int i=0;i<(int)M6.size();++i) IDX6[M6[i][0]][M6[i][1]][M6[i][2]][M6[i][3]][M6[i][4]] = i;
    for (int i=0;i<(int)M8.size();++i) IDX8[M8[i][0]][M8[i][1]][M8[i][2]][M8[i][3]][M8[i][4]] = i;
}

// Independent DIRECT S_5 (120-permutation) expansion for BOTH per(A) and per(AA^T)!
static void build_H5_direct_S5(const int M[6][5][5], i128 mult_A2, array<i128, 3003>& H) {
    array<i128, 252> pA{};
    for (int p = 0; p < 120; ++p) {
        int c0=PERMS[p][0], c1=PERMS[p][1], c2=PERMS[p][2], c3=PERMS[p][3], c4=PERMS[p][4];
        for (int k0=0;k0<6;++k0) { int v0=M[k0][0][c0]; if (!v0) continue;
        for (int k1=0;k1<6;++k1) { int v1=v0*M[k1][1][c1]; if (!v1) continue;
        for (int k2=0;k2<6;++k2) { int v2=v1*M[k2][2][c2]; if (!v2) continue;
        for (int k3=0;k3<6;++k3) { int v3=v2*M[k3][3][c3]; if (!v3) continue;
        for (int k4=0;k4<6;++k4) { int v4=v3*M[k4][4][c4]; if (!v4) continue;
            uint8_t d[6]={0,0,0,0,0,0}; d[k0]++; d[k1]++; d[k2]++; d[k3]++; d[k4]++;
            pA[IDX5[d[0]][d[1]][d[2]][d[3]][d[4]]] += v4;
        }}}}}
    }
    H.fill(0);
    for (int i=0;i<252;++i) {
        if (!pA[i]) continue;
        H[MUL55[i][i]] += mult_A2 * pA[i] * pA[i];
        for (int j=i+1;j<252;++j) {
            if (!pA[j]) continue;
            H[MUL55[i][j]] += 2 * mult_A2 * pA[i] * pA[j];
        }
    }

    // G = A A^T entries as sparse lists of (idx2, coeff)
    vector<pair<int, int>> G[5][5];
    for (int i=0;i<5;++i) for (int j=0;j<5;++j) {
        for (int a=0;a<6;++a) for (int b=a;b<6;++b) {
            int s = 0;
            for (int l=0;l<5;++l) {
                s += M[a][i][l] * M[b][j][l];
                if (a != b) s += M[b][i][l] * M[a][j][l];
            }
            if (s) G[i][j].push_back({IDX2[a][b], s});
        }
    }

    // Direct sum over all 120 permutations of S_5 for per(G)!
    array<i128, 3003> pG{};
    for (int p = 0; p < 120; ++p) {
        const auto& g0 = G[0][PERMS[p][0]]; if (g0.empty()) continue;
        const auto& g1 = G[1][PERMS[p][1]]; if (g1.empty()) continue;
        const auto& g2 = G[2][PERMS[p][2]]; if (g2.empty()) continue;
        const auto& g3 = G[3][PERMS[p][3]]; if (g3.empty()) continue;
        const auto& g4 = G[4][PERMS[p][4]]; if (g4.empty()) continue;

        vector<i128> d4(M4.size(), 0);
        for (auto [k0, c0] : g0) {
            const auto& m0 = M2[k0];
            for (auto [k1, c1] : g1) {
                const auto& m1 = M2[k1];
                d4[IDX4[m0[0]+m1[0]][m0[1]+m1[1]][m0[2]+m1[2]][m0[3]+m1[3]][m0[4]+m1[4]]] += (i128)c0 * c1;
            }
        }
        vector<i128> d6(M6.size(), 0);
        for (int i=0;i<(int)M4.size();++i) {
            if (!d4[i]) continue;
            const auto& m0 = M4[i];
            for (auto [k2, c2] : g2) {
                const auto& m1 = M2[k2];
                d6[IDX6[m0[0]+m1[0]][m0[1]+m1[1]][m0[2]+m1[2]][m0[3]+m1[3]][m0[4]+m1[4]]] += d4[i] * c2;
            }
        }
        vector<i128> d8(M8.size(), 0);
        for (int i=0;i<(int)M6.size();++i) {
            if (!d6[i]) continue;
            const auto& m0 = M6[i];
            for (auto [k3, c3] : g3) {
                const auto& m1 = M2[k3];
                d8[IDX8[m0[0]+m1[0]][m0[1]+m1[1]][m0[2]+m1[2]][m0[3]+m1[3]][m0[4]+m1[4]]] += d6[i] * c3;
            }
        }
        for (int i=0;i<(int)M8.size();++i) {
            if (!d8[i]) continue;
            const auto& m0 = M8[i];
            for (auto [k4, c4] : g4) {
                const auto& m1 = M2[k4];
                pG[IDX10[m0[0]+m1[0]][m0[1]+m1[1]][m0[2]+m1[2]][m0[3]+m1[3]][m0[4]+m1[4]]] += d8[i] * c4;
            }
        }
    }
    for (int i=0;i<3003;++i) H[i] -= 24 * pG[i];
}

static void split_poly(const array<i128, 3003>& P, int u, int v, array<i128, 3003>& C0, array<i128, 3003>& C1) {
    C0.fill(0); C1.fill(0);
    for (int idx=0; idx<3003; ++idx) {
        i128 c = P[idx]; if (!c) continue;
        auto m = MON10[idx]; int du = m[u], dv = m[v];
        for (int j=0; j<=du; ++j) {
            auto m0 = m; m0[u] = (uint8_t)j; m0[v] = (uint8_t)(du+dv-j);
            C0[IDX10[m0[0]][m0[1]][m0[2]][m0[3]][m0[4]]] += c * BINOM[du][j];
        }
        for (int j=0; j<=dv; ++j) {
            auto m1 = m; m1[u] = (uint8_t)(du+j); m1[v] = (uint8_t)(dv-j);
            C1[IDX10[m1[0]][m1[1]][m1[2]][m1[3]][m1[4]]] += c * BINOM[dv][j];
        }
    }
}

static bool replay_tree(const array<i128, 3003>& P, bool is_latin_cone, const string& tree, size_t& pos, int& leaves, int& max_bits) {
    if (pos >= tree.size()) return false;
    char ch = tree[pos++];
    if (ch == 'L') {
        i128 mx = 0;
        for (int i=0;i<3003;++i) {
            if (P[i] < 0) return false;
            i128 a = P[i] < 0 ? -P[i] : P[i];
            if (a > mx) mx = a;
        }
        int bw = bit_width_128(mx);
        if (bw > max_bits) max_bits = bw;
        if (bw > 115) return false;
        if (is_latin_cone) {
            if (P[IDX10[10][0][0][0][0]] != 0) return false;
            for (int k=1;k<6;++k) {
                uint8_t m9[6]={9,0,0,0,0,0}; m9[k]=1;
                if (P[IDX10[m9[0]][m9[1]][m9[2]][m9[3]][m9[4]]] != 0) return false;
                uint8_t m8[6]={8,0,0,0,0,0}; m8[k]=2;
                if (P[IDX10[m8[0]][m8[1]][m8[2]][m8[3]][m8[4]]] <= 0) return false;
            }
        } else {
            for (int k=0;k<6;++k) {
                uint8_t m[6]={0,0,0,0,0,0}; m[k]=10;
                if (P[IDX10[m[0]][m[1]][m[2]][m[3]][m[4]]] <= 0) return false;
            }
        }
        leaves++;
        return true;
    }
    int eid = ch - 'a';
    if (eid < 0 || eid >= 15) return false;
    int u = EDGES[eid].first, v = EDGES[eid].second;
    array<i128, 3003> C0, C1;
    split_poly(P, u, v, C0, C1);
    if (is_latin_cone) { reduce_poly_gcd(C0); reduce_poly_gcd(C1); }
    bool lat0 = is_latin_cone;
    bool lat1 = is_latin_cone && (u != 0);
    return replay_tree(C0, lat0, tree, pos, leaves, max_bits) &&
           replay_tree(C1, lat1, tree, pos, leaves, max_bits);
}

static bool verify_nonlatin_batch(const string& cert_file, int expected_cnt, bool run_neg_ctrls) {
    ifstream fin(cert_file);
    int p1, p2, p3, p4, p5, stab;
    string tree;
    int cnt = 0, leaves = 0, max_bits = 0;
    bool neg1_done = false, neg2_done = false;
    while (fin >> p1 >> p2 >> p3 >> p4 >> p5 >> stab >> tree) {
        cnt++;
        int s[6] = {0, p1, p2, p3, p4, p5};
        int M[6][5][5] = {{{0}}};
        for (int k=0;k<6;++k) for (int i=0;i<5;++i) M[k][i][PERMS[s[k]][i]] = 1;
        array<i128, 3003> H;
        build_H5_direct_S5(M, 625, H);
        size_t pos = 0;
        if (!replay_tree(H, false, tree, pos, leaves, max_bits) || pos != tree.size()) {
            cerr << "FAIL on orbit " << p1 << " " << p2 << " " << p3 << " " << p4 << " " << p5 << "\n";
            return false;
        }
        if (run_neg_ctrls && !neg1_done && tree.size() > 3) {
            // Negative Control 1: wrong constant 24 vs 625
            array<i128, 3003> Hbad;
            build_H5_direct_S5(M, 24, Hbad);
            size_t pbad = 0; int lbad = 0, bbad = 0;
            if (replay_tree(Hbad, false, tree, pbad, lbad, bbad)) {
                cerr << "ERROR: Neg ctrl 1 (24 vs 625) unexpectedly passed!\n";
                return false;
            }
            neg1_done = true;
            cout << "[NEG CTRL 1] Wrong constant 24 vs 625 on multi-leaf orbit: [REJECTED as expected]\n";
        }
        if (run_neg_ctrls && !neg2_done && tree.size() > 3) {
            // Negative Control 2: corrupted tree 'L'
            size_t pbad = 0; int lbad = 0, bbad = 0;
            if (replay_tree(H, false, "L", pbad, lbad, bbad)) {
                cerr << "ERROR: Neg ctrl 2 (corrupted tree 'L') unexpectedly passed!\n";
                return false;
            }
            neg2_done = true;
            cout << "[NEG CTRL 2] Corrupted tree 'L' on multi-leaf orbit: [REJECTED as expected]\n";
        }
    }
    if (cnt != expected_cnt) {
        cerr << "Count mismatch in " << cert_file << ": " << cnt << " != " << expected_cnt << "\n";
        return false;
    }
    cout << "[VERIFIED] " << cert_file << ": " << cnt << "/" << expected_cnt
         << " orbits (" << leaves << " leaves, max_bits=" << max_bits << ") via DIRECT S_5 expansion!\n";
    return true;
}

static bool verify_latin_batch(const string& cert_file, int expected_cnt) {
    ifstream fin(cert_file);
    int p1, p2, p3, p4, p5, stab, extra;
    int cnt = 0, leaves = 0, max_bits = 0;
    const uint32_t FULL = (1u << 25) - 1u;

    while (fin >> p1 >> p2 >> p3 >> p4 >> p5 >> stab >> extra) {
        cnt++;
        int s[6] = {0, p1, p2, p3, p4, p5};
        // Independently verify that omitting `extra` gives a 5x5 Latin square
        uint32_t m = 0;
        for (int k=0;k<6;++k) if (k != extra) m |= MASK25[s[k]];
        if (m != FULL) { cerr << "Not a Latin square!\n"; return false; }

        int lat5[5], idx = 0;
        for (int k=0;k<6;++k) if (k != extra) lat5[idx++] = s[k];
        int p_extra = s[extra];

        for (int ord = 0; ord < 120; ++ord) {
            string tree;
            if (!(fin >> tree)) return false;
            int M[6][5][5] = {{{0}}};
            for (int i=0;i<5;++i) for (int j=0;j<5;++j) M[0][i][j] = 12;
            int mults[4] = {15, 20, 30, 60};
            for (int c=0;c<4;++c) {
                int kcnt = 4 - c;
                for (int t=0;t<kcnt;++t) {
                    int pid = lat5[PERMS[ord][t]];
                    for (int i=0;i<5;++i) M[c+1][i][PERMS[pid][i]] += mults[c];
                }
            }
            for (int i=0;i<5;++i) M[5][i][PERMS[p_extra][i]] = 60;

            array<i128, 3003> H;
            build_H5_direct_S5(M, 625, H);
            reduce_poly_gcd(H);
            size_t pos = 0;
            if (!replay_tree(H, true, tree, pos, leaves, max_bits) || pos != tree.size()) {
                cerr << "FAIL on Latin orbit " << cnt << " ord=" << ord << "\n";
                return false;
            }
        }
    }
    if (cnt != expected_cnt) {
        cerr << "Latin count mismatch: " << cnt << " != " << expected_cnt << "\n";
        return false;
    }
    cout << "[VERIFIED] " << cert_file << ": " << cnt << "/" << expected_cnt
         << " J_5-containing orbits (2,280 ordering cones, " << leaves
         << " leaves, max_bits=" << max_bits << ") via DIRECT S_5 expansion!\n";
    return true;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    init_tables();
    bool ok = true;
    ok &= verify_nonlatin_batch("round5/certificates/k6_batch1_fid_e13_cert.txt", 62, true);
    ok &= verify_nonlatin_batch("round5/certificates/k6_batch2_fid_e14_cert.txt", 977, false);
    ok &= verify_latin_batch("round5/certificates/k6_batch0_latin19_cert.txt", 19);
    auto t1 = chrono::steady_clock::now();
    double secs = chrono::duration<double>(t1 - t0).count();
    if (ok) {
        cout << "ALL ROUND 5 K6 BATCHED CERTIFICATES + 2 NEGATIVE CONTROLS INDEPENDENTLY VERIFIED in " << secs << "s.\n";
        return 0;
    }
    return 1;
}
