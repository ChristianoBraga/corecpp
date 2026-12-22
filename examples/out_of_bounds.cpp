// Core C++ example, dynamic arrays. An index outside the array is a trapped
// runtime error in Core C++. In C++17 out-of-bounds subscripting is undefined
// behaviour, and the program may return any value or crash. Exit code 134 in
// Core C++.
int main() {
  int* v = new int[2]();
  v[0] = 1;
  v[1] = 2;
  int r = v[2];
  delete[] v;
  return r;
}
