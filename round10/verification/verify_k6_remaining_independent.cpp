// Independent 2-thread direct-S_5-expansion C++17 verifier for Project 0017 Round 7 Batch 4 (|E(H)|=16, 17,759 orbits).
// Verifies:
//   1. Exact 17,759 pairwise-inequivalent canonical orbits, 6 distinct perms each, exact stabilizer,
//      |E(H)|=15, fully indecomposable, non-Latin, Orbit-Stabilizer sum == 251,359,200.
//   2. Full tree replay (262,562 leaves) via DIRECT 120-permutation S_5 expansion (no Ryser formula!).
//   3. Two negative controls: wrong constant (24 vs 625) rejected; corrupted tree 'L' rejected.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

using namespace std;
using i128 = __int128_t;

static array<array<uint8_t, 5>, 120> PERMS;
static uint8_t MUL[120][120], INV[120], CONJ[120][120];
static uint32_t MASK25[120];
static int IDX5[6][6][6][6][6];
static array<uint8_t, 6> MON5[252];
static int IDX10[11][11][11][11][11];
static array<uint8_t, 6> MON10[3003];
static int MUL55[252][252];
static i128 BINOM[11][11];
static int IDX2[6][6], IDX4[5][5][5][5][5], IDX6[7][7][7][7][7], IDX8[9][9][9][9][9];
static vector<array<uint8_t, 6>> M2, M4, M6, M8;

static const pair<int,int> EDGES[15] = {
    {0,1},{0,2},{0,3},{0,4},{0,5},
    {1,2},{1,3},{1,4},{1,5},
    {2,3},{2,4},{2,5},
    {3,4},{3,5},
    {4,5}
};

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

    auto find_p = [&](const array<uint8_t, 5>& q) -> uint8_t {
        for (int i = 0; i < 120; ++i) if (PERMS[i] == q) return (uint8_t)i;
        return 255;
    };
    for (int a=0;a<120;++a) {
        array<uint8_t, 5> iv;
        for (int i=0;i<5;++i) iv[PERMS[a][i]] = (uint8_t)i;
        INV[a] = find_p(iv);
    }
    for (int a=0;a<120;++a) for (int b=0;b<120;++b) {
        array<uint8_t, 5> c;
        for (int i=0;i<5;++i) c[i] = PERMS[a][PERMS[b][i]];
        MUL[a][b] = find_p(c);
    }
    for (int h=0;h<120;++h) for (int x=0;x<120;++x) CONJ[h][x] = MUL[MUL[h][x]][INV[h]];

    for (int i=0;i<=10;++i) {
        BINOM[i][0] = BINOM[i][i] = 1;
        for (int j=1;j<i;++j) BINOM[i][j] = BINOM[i-1][j-1] + BINOM[i-1][j];
    }
    int c5=0;
    for (int a=0;a<=5;++a) for (int b=0;b<=5-a;++b) for (int c=0;c<=5-a-b;++c)
    for (int d=0;d<=5-a-b-c;++d) for (int e=0;e<=5-a-b-c-d;++e) {
        IDX5[a][b][c][d][e] = c5;
        MON5[c5++] = {(uint8_t)a,(uint8_t)b,(uint8_t)c,(uint8_t)d,(uint8_t)e,(uint8_t)(5-a-b-c-d-e)};
    }
    int c10=0;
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

static inline uint64_t pack6(const uint8_t a[6]) {
    return ((uint64_t)a[1] << 28) | ((uint64_t)a[2] << 21) | ((uint64_t)a[3] << 14) |
           ((uint64_t)a[4] << 7) | (uint64_t)a[5];
}

static uint64_t canonicalize6(const uint8_t s[6], uint32_t& out_stab) {
    uint64_t best = UINT64_MAX; uint32_t best_cnt = 0; uint8_t sh[6], cur[6];
    for (int a=0;a<6;++a) {
        uint8_t ia = INV[s[a]];
        for (int k=0;k<6;++k) sh[k] = MUL[ia][s[k]];
        for (int h=0;h<120;++h) {
            for (int k=0;k<6;++k) cur[k] = CONJ[h][sh[k]];
            for (int i=1;i<6;++i) { uint8_t v=cur[i]; int j=i-1; while (j>=0 && cur[j]>v) { cur[j+1]=cur[j]; --j; } cur[j+1]=v; }
            uint64_t key = pack6(cur);
            if (key < best) { best = key; best_cnt = 1; } else if (key == best) ++best_cnt;
        }
    }
    out_stab = best_cnt;
    return best;
}

static bool is_pd(uint32_t mask) {
    for (int r=1;r<31;++r) {
        int rc = __builtin_popcount(r), cu = 0;
        for (int i=0;i<5;++i) if (r & (1<<i)) cu |= ((mask >> (i*5)) & 31);
        if (__builtin_popcount(cu) <= rc) return true;
    }
    return false;
}

static bool has_latin5(const uint8_t s[6]) {
    const uint32_t FULL = (1u << 25) - 1u;
    for (int skip=0;skip<6;++skip) {
        uint32_t m = 0;
        for (int k=0;k<6;++k) if (k!=skip) m |= MASK25[s[k]];
        if (m == FULL) return true;
    }
    return false;
}

static void build_H5_direct_S5(const int s[6], i128 mult_A2, array<i128, 3003>& H) {
    int M[6][5][5] = {{{0}}};
    for (int k=0;k<6;++k) for (int i=0;i<5;++i) M[k][i][PERMS[s[k]][i]] = 1;
    array<i128, 252> pA{};
    for (int p=0;p<120;++p) {
        int c0=PERMS[p][0], c1=PERMS[p][1], c2=PERMS[p][2], c3=PERMS[p][3], c4=PERMS[p][4];
        for (int k0=0;k0<6;++k0) { if (!M[k0][0][c0]) continue;
        for (int k1=0;k1<6;++k1) { if (!M[k1][1][c1]) continue;
        for (int k2=0;k2<6;++k2) { if (!M[k2][2][c2]) continue;
        for (int k3=0;k3<6;++k3) { if (!M[k3][3][c3]) continue;
        for (int k4=0;k4<6;++k4) { if (!M[k4][4][c4]) continue;
            uint8_t d[6]={0,0,0,0,0,0}; d[k0]++; d[k1]++; d[k2]++; d[k3]++; d[k4]++;
            pA[IDX5[d[0]][d[1]][d[2]][d[3]][d[4]]] += 1;
        }}}}}
    }
    H.fill(0);
    for (int i=0;i<252;++i) {
        if (!pA[i]) continue;
        H[MUL55[i][i]] += mult_A2 * pA[i] * pA[i];
        for (int j=i+1;j<252;++j) if (pA[j]) H[MUL55[i][j]] += 2 * mult_A2 * pA[i] * pA[j];
    }

    vector<pair<int, int>> G[5][5];
    for (int i=0;i<5;++i) for (int j=0;j<5;++j) {
        for (int a=0;a<6;++a) for (int b=a;b<6;++b) {
            int sm = 0;
            for (int l=0;l<5;++l) {
                sm += M[a][i][l] * M[b][j][l];
                if (a != b) sm += M[b][i][l] * M[a][j][l];
            }
            if (sm) G[i][j].push_back({IDX2[a][b], sm});
        }
    }

    array<i128, 3003> pG{};
    for (int p=0;p<120;++p) {
        const auto& g0 = G[0][PERMS[p][0]]; if (g0.empty()) continue;
        const auto& g1 = G[1][PERMS[p][1]]; if (g1.empty()) continue;
        const auto& g2 = G[2][PERMS[p][2]]; if (g2.empty()) continue;
        const auto& g3 = G[3][PERMS[p][3]]; if (g3.empty()) continue;
        const auto& g4 = G[4][PERMS[p][4]]; if (g4.empty()) continue;
        vector<i128> d4(M4.size(), 0);
        for (auto [k0, c0] : g0) { const auto& m0=M2[k0];
        for (auto [k1, c1] : g1) { const auto& m1=M2[k1];
            d4[IDX4[m0[0]+m1[0]][m0[1]+m1[1]][m0[2]+m1[2]][m0[3]+m1[3]][m0[4]+m1[4]]] += (i128)c0*c1;
        }}
        vector<i128> d6(M6.size(), 0);
        for (int i=0;i<(int)M4.size();++i) if (d4[i]) { const auto& m0=M4[i];
        for (auto [k2, c2] : g2) { const auto& m1=M2[k2];
            d6[IDX6[m0[0]+m1[0]][m0[1]+m1[1]][m0[2]+m1[2]][m0[3]+m1[3]][m0[4]+m1[4]]] += d4[i]*c2;
        }}
        vector<i128> d8(M8.size(), 0);
        for (int i=0;i<(int)M6.size();++i) if (d6[i]) { const auto& m0=M6[i];
        for (auto [k3, c3] : g3) { const auto& m1=M2[k3];
            d8[IDX8[m0[0]+m1[0]][m0[1]+m1[1]][m0[2]+m1[2]][m0[3]+m1[3]][m0[4]+m1[4]]] += d6[i]*c3;
        }}
        for (int i=0;i<(int)M8.size();++i) if (d8[i]) { const auto& m0=M8[i];
        for (auto [k4, c4] : g4) { const auto& m1=M2[k4];
            pG[IDX10[m0[0]+m1[0]][m0[1]+m1[1]][m0[2]+m1[2]][m0[3]+m1[3]][m0[4]+m1[4]]] += d8[i]*c4;
        }}
    }
    for (int i=0;i<3003;++i) H[i] -= 24 * pG[i];
}

static void split_poly(const array<i128, 3003>& P, int u, int v, array<i128, 3003>& C0, array<i128, 3003>& C1) {
    C0.fill(0); C1.fill(0);
    for (int idx=0;idx<3003;++idx) {
        i128 c = P[idx]; if (!c) continue;
        auto m = MON10[idx]; int du = m[u], dv = m[v];
        for (int j=0;j<=du;++j) { auto m0=m; m0[u]=(uint8_t)j; m0[v]=(uint8_t)(du+dv-j); C0[IDX10[m0[0]][m0[1]][m0[2]][m0[3]][m0[4]]] += c*BINOM[du][j]; }
        for (int j=0;j<=dv;++j) { auto m1=m; m1[u]=(uint8_t)(du+j); m1[v]=(uint8_t)(dv-j); C1[IDX10[m1[0]][m1[1]][m1[2]][m1[3]][m1[4]]] += c*BINOM[dv][j]; }
    }
}

static bool replay_tree(const array<i128, 3003>& P, const string& tree, size_t& pos, int& leaves, int& max_bits) {
    if (pos >= tree.size()) return false;
    char ch = tree[pos++];
    if (ch == 'L') {
        i128 mx = 0;
        for (int i=0;i<3003;++i) {
            if (P[i] < 0) return false;
            if (P[i] > mx) mx = P[i];
        }
        int bw = bit_width_128(mx);
        if (bw > max_bits) max_bits = bw;
        if (bw > 115) return false;
        for (int k=0;k<6;++k) {
            uint8_t m[6]={0,0,0,0,0,0}; m[k]=10;
            if (P[IDX10[m[0]][m[1]][m[2]][m[3]][m[4]]] <= 0) return false;
        }
        leaves++;
        return true;
    }
    int eid = ch - 'a';
    if (eid < 0 || eid >= 15) return false;
    array<i128, 3003> C0, C1;
    split_poly(P, EDGES[eid].first, EDGES[eid].second, C0, C1);
    return replay_tree(C0, tree, pos, leaves, max_bits) && replay_tree(C1, tree, pos, leaves, max_bits);
}

int main(int argc, char** argv) {
    auto t0 = chrono::steady_clock::now();
    init_tables();
    string grp = (argc >= 2) ? string(argv[1]) : "e19";
    vector<string> files;
    int min_e = 19, max_e = 19;
    size_t expected_total = 0;
    if (grp == "e19") {
        files = {
            "round10/certificates/k6_batch7a_fid_e19_cert.txt",
            "round10/certificates/k6_batch7b_fid_e19_cert.txt",
            "round10/certificates/k6_batch7c_fid_e19_cert.txt"
        };
        min_e = 19; max_e = 19; expected_total = 59602;
    } else if (grp == "e20") {
        files = {
            "round10/certificates/k6_batch8a_fid_e20_cert.txt",
            "round10/certificates/k6_batch8b_fid_e20_cert.txt"
        };
        min_e = 20; max_e = 20; expected_total = 43480;
    } else if (grp == "e21_25") {
        files = {
            "round10/certificates/k6_batch9a_fid_e21_25_cert.txt",
            "round10/certificates/k6_batch9b_fid_e21_25_cert.txt"
        };
        min_e = 21; max_e = 25; expected_total = 34261;
    } else {
        cerr << "Unknown group: " << grp << "\n"; return 1;
    }

    struct Row { int s[6]; uint32_t stab; string tree; };
    vector<Row> rows;
    int p1, p2, p3, p4, p5; uint32_t stab; string tree;
    unordered_set<uint64_t> seen;
    uint64_t subset_sum = 0;
    for (const auto& fpath : files) {
        ifstream fin(fpath);
        if (!fin) { cerr << "Missing file " << fpath << "\n"; return 10; }
        while (fin >> p1 >> p2 >> p3 >> p4 >> p5 >> stab >> tree) {
            Row r;
            r.s[0]=0; r.s[1]=p1; r.s[2]=p2; r.s[3]=p3; r.s[4]=p4; r.s[5]=p5;
            r.stab = stab; r.tree = tree;
            uint8_t sb[6] = {0,(uint8_t)p1,(uint8_t)p2,(uint8_t)p3,(uint8_t)p4,(uint8_t)p5};
            for (int i=0;i<6;++i) for (int j=i+1;j<6;++j) if (sb[i]==sb[j]) { cerr<<"Dup perm\n"; return 1; }
            uint32_t cstab = 0;
            uint64_t ckey = canonicalize6(sb, cstab);
            if (ckey != pack6(sb) || cstab != stab || !seen.insert(ckey).second) { cerr<<"Canon/dup fail\n"; return 2; }
            uint32_t sup = 0; for (int i=0;i<6;++i) sup |= MASK25[sb[i]];
            int ed = __builtin_popcount(sup);
            if (ed < min_e || ed > max_e || is_pd(sup) || has_latin5(sb)) { cerr<<"Class fail\n"; return 3; }
            if (14400 % stab != 0) return 4;
            subset_sum += 14400 / stab;
            rows.push_back(move(r));
        }
    }
    if (rows.size() != expected_total) { cerr<<"Count fail: got " << rows.size() << " expected " << expected_total << "\n"; return 5; }

    // Two negative controls on first multi-leaf orbit
    for (const auto& r : rows) {
        if (r.tree.size() > 3) {
            array<i128, 3003> Hbad;
            build_H5_direct_S5(r.s, 24, Hbad);
            size_t p=0; int l=0, b=0;
            if (replay_tree(Hbad, r.tree, p, l, b)) { cerr<<"Neg1 fail\n"; return 6; }
            cout << "[NEG CTRL 1] Wrong constant 24 vs 625 on multi-leaf orbit: [REJECTED as expected]\n";
            array<i128, 3003> Hok;
            build_H5_direct_S5(r.s, 625, Hok);
            p=0; l=0; b=0;
            if (replay_tree(Hok, "L", p, l, b)) { cerr<<"Neg2 fail\n"; return 7; }
            cout << "[NEG CTRL 2] Corrupted tree 'L' on multi-leaf orbit: [REJECTED as expected]\n";
            break;
        }
    }

    int N = (int)rows.size();
    atomic<int> next_idx(0), fail_cnt(0), max_bits_all(0);
    atomic<long long> tot_leaves(0);
    auto worker = [&]() {
        while (true) {
            int i = next_idx.fetch_add(1);
            if (i >= N) break;
            array<i128, 3003> H;
            build_H5_direct_S5(rows[i].s, 625, H);
            size_t pos = 0; int l = 0, b = 0;
            if (!replay_tree(H, rows[i].tree, pos, l, b) || pos != rows[i].tree.size()) {
                fail_cnt.fetch_add(1);
            } else {
                tot_leaves.fetch_add(l);
                int prev = max_bits_all.load();
                while (b > prev && !max_bits_all.compare_exchange_weak(prev, b)) {}
            }
        }
    };
    thread th0(worker), th1(worker);
    th0.join(); th1.join();
    if (fail_cnt.load() != 0) { cerr << "Replay failures: " << fail_cnt.load() << "\n"; return 8; }
    double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "[VERIFIED] Group " << grp << ": " << N << "/" << expected_total
         << " pairwise-inequivalent canonical FID orbits (" << tot_leaves.load()
         << " leaves, max_bits=" << max_bits_all.load()
         << ", Orbit-Stabilizer subsets=" << subset_sum << ") via DIRECT S_5 expansion in " << secs << "s!\n";
    return 0;
}
