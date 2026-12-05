#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "tinydng.h"

int main(int argc, char **argv) {
  FILE *f;
  long sz;
  unsigned char *buf;
  tinydng_error err;
  tinydng_context *ctx;
  tinydng_document *doc;
  tinydng_decode_options opts;
  tinydng_pixels px;
  size_t n, i;
  if (argc < 2) return 1;
  f = fopen(argv[1], "rb");
  if (!f) return 1;
  fseek(f, 0, SEEK_END);
  sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  buf = (unsigned char *)malloc((size_t)sz);
  if (!buf) return 1;
  if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) return 1;
  fclose(f);
  memset(&err, 0, sizeof(err));
  ctx = tinydng_context_create(NULL, &err);
  if (!ctx) return 1;
  doc = NULL;
  if (tinydng_open_memory(ctx, buf, (size_t)sz, NULL, &doc, &err) != TINYDNG_OK) return 1;
  memset(&opts, 0, sizeof(opts));
  opts.num_threads = 1;
  memset(&px, 0, sizeof(px));
  if (tinydng_decode_image(ctx, doc, 0, &opts, &px, &err) != TINYDNG_OK) return 1;
  n = (size_t)px.width * px.height * px.samples_per_pixel *
      (px.bits_per_sample / 8u);
  printf("size=%zu\n", n);
  for (i = 0; i + 1 < n && i < 512; i += 2) {
    printf("%u ", (unsigned)(px.data[i] | ((unsigned)px.data[i + 1] << 8)));
  }
  printf("\n");
  tinydng_pixels_free(ctx, &px);
  tinydng_document_destroy(ctx, doc);
  tinydng_context_destroy(ctx);
  free(buf);
  return 0;
}
