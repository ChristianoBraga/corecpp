// Core C++ example, references. A reference to a field and a reference to an
// array element alias locations inside objects and arrays, and writes through
// them are observed through the original object and array. Exit code 79.
class P {
public:
  int a;
  int b;
};

int main() {
  P* p = new P();
  int& a = p->a;
  a = 7;
  int* v = new int[3]();
  int& e = v[1];
  e = 9;
  int r = p->a * 10 + v[1];
  delete[] v;
  delete p;
  return r;
}
