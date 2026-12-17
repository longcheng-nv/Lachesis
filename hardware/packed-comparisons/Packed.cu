#include <cstdio>
#include <cuda_runtime.h>

#define CHECK(call) do { cudaError_t e = (call); if (e != cudaSuccess) { std::fprintf(stderr, "%s: %s\n", #call, cudaGetErrorString(e)); return 2; } } while (0)

__global__ void packed(const unsigned *pairs, unsigned *result) {
  int t = threadIdx.x;
  unsigned x = pairs[2*t], y = pairs[2*t+1];
  unsigned *out = result + t * 8;
  unsigned v;
#define STORE(slot, op) asm volatile(op " %0, %1, %2;" : "=r"(v) : "r"(x), "r"(y)); out[slot] = v
  STORE(0, "set.nan.u32.bf16x2");
  STORE(1, "set.nan.u32.f16x2");
  STORE(2, "set.gt.u32.f16x2");
  STORE(3, "set.ge.u32.f16x2");
  STORE(4, "max.s16x2");
  STORE(5, "min.s16x2");
  STORE(6, "max.u16x2");
  STORE(7, "min.u16x2");
}
int main() {
  const unsigned pairs[] = {0x7fc03f80,0, 0x3f807fc0,0, 0x7f817fc1,0, 0x80000000,0,
      0x7c007e00,0x7c007c00, 0x80017fff,0x7fff8001, 0x0001ffff,0, 0x3c00bc00,0xbc003c00};
  constexpr int n = sizeof(pairs)/(2*sizeof(unsigned));
  unsigned *in, *out, host[n*8];
  CHECK(cudaMalloc(&in,sizeof(pairs)));
  CHECK(cudaMalloc(&out,sizeof(host)));
  CHECK(cudaMemcpy(in,pairs,sizeof(pairs),cudaMemcpyHostToDevice));
  packed<<<1,n>>>(in,out);
  CHECK(cudaGetLastError());
  CHECK(cudaMemcpy(host,out,sizeof(host),cudaMemcpyDeviceToHost));
  for (int i=0; i<n; ++i) {
    std::printf("%08x %08x",pairs[2*i],pairs[2*i+1]);
    for (int j=0; j<8; ++j) std::printf(" %08x",host[8*i+j]);
    std::printf("\n");
  }
  CHECK(cudaFree(in));
  CHECK(cudaFree(out));
}
