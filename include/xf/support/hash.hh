#pragma once

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <string_view>

#include "xf/support/types.hh"

namespace xf {

inline u64 hash_mix(u64 a, u64 b) noexcept {
    __uint128_t prod = static_cast<__uint128_t>(a) * static_cast<__uint128_t>(b);

    return static_cast<u64>(prod) ^ static_cast<u64>(prod >> 64);
}

inline u64 hash_u64(u64 x) noexcept {
    constexpr u64 k1 = 0x9e3779b97f4a7c15ULL;
    constexpr u64 k2 = 0xbf58476d1ce4e5b9ULL;

    return hash_mix(x ^ k1, k2);
}

inline u64 load_u32_le(const char* p) noexcept {
    u32 v = 0;
    std::memcpy(&v, p, sizeof(v));

    return static_cast<u64>(v);
}

inline u64 load_u64_le(const char* p) noexcept {
    u64 v = 0;
    std::memcpy(&v, p, sizeof(v));

    return v;
}

inline u64 hash_bytes(const char* data, std::size_t len) noexcept {
    constexpr u64 s0 = 0xa0761d6478bd642fULL;
    constexpr u64 s1 = 0xe7037ed1a0b428dbULL;
    constexpr u64 s2 = 0x8ebc6af09c88c6e3ULL;
    constexpr u64 s3 = 0x589965cc75374cc3ULL;

    u64 seed = s0 ^ hash_mix(s1, static_cast<u64>(len));
    u64 a    = 0;
    u64 b    = 0;

    if (len <= 16) {
        if (len >= 4) {
            std::size_t half = (len >> 3) << 2;
            a = (load_u32_le(data) << 32) | load_u32_le(data + half);
            b = (load_u32_le(data + len - 4) << 32) | load_u32_le(data + len - 4 - half);
        } else if (len > 0) {
            a = (static_cast<u64>(static_cast<u8>(data[0])) << 16)
              | (static_cast<u64>(static_cast<u8>(data[len >> 1])) << 8)
              | static_cast<u64>(static_cast<u8>(data[len - 1]));
        }
    } else {
        std::size_t rem = len;
        const char* p   = data;

        while (rem > 16) {
            seed = hash_mix(load_u64_le(p) ^ s1, load_u64_le(p + 8) ^ seed);
            p   += 16;
            rem -= 16;
        }

        a = load_u64_le(p + rem - 16);
        b = load_u64_le(p + rem - 8);
    }

    return hash_mix(s2 ^ static_cast<u64>(len), hash_mix(a ^ s1, b ^ seed ^ s3));
}

inline u64 hash_str(std::string_view sv) noexcept {
    return hash_bytes(sv.data(), sv.size());
}

inline u32 hash_tag32(u64 h) noexcept {
    u32 tag = static_cast<u32>(h >> 32);

    return tag == 0 ? 1u : tag;
}

} // namespace xf
