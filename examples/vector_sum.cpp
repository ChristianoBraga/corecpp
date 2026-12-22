// Core C++ example, dynamic arrays. A dynamic array is created with new int[n](),
// reached through a pointer, and v[i] denotes the location of its element i. The
// elements are value-initialized to 0. Exit code 6.
int main() {
  int* v = new int[3]();
  v[0] = 1;
  v[1] = 2;
  v[2] = 3;
  int s = 0;
  for (int i = 0; i < 3; i = i + 1) {
    s = s + v[i];
  }
  delete[] v;
  return s;
}
