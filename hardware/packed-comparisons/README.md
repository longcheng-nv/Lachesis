# Packed integer and half comparisons

Run `nvcc -arch=sm_90a Packed.cu -o packed && ./packed` on an H200. The first two lines of [results.txt](results.txt) identify the device, driver and CUDA version used for this capture. Each subsequent row has two input words and eight output words in hexadecimal, with low bits in lane zero.

| Output column | PTX |
| --- | --- |
| 1 | set.nan.u32.bf16x2 |
| 2 | set.nan.u32.f16x2 |
| 3 | set.gt.u32.f16x2 |
| 4 | set.ge.u32.f16x2 |
| 5–8 | max.s16x2, min.s16x2, max.u16x2, min.u16x2 |

The [PTX ISA half comparison section](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html#half-precision-comparison-instructions-set) specifies an integer true value with all bits set. Its packed pseudocode also checks a BF16 *source* in the floating destination branch. The first three rows distinguish these readings for integer destinations. Each true BF16 lane yielded 0xffff on this device.

[Tests/Packed.lean](../../Lachesis/Tests/Packed.lean) evaluates the decoded instruction sequences on these eight pairs using the model step. This is finite evidence for this compilation and GPU. The separate arithmetic lemmas establish the split, bounds and packing properties for arbitrary words.
