// Core C++ example, reference parameters. A reference parameter may be bound
// to a field or to an array element, because both denote locations.
// Exit code 21.
class P {
public:
  int a;
};

void inc(int& r) {
  r = r + 1;
}

int main() {
  P* p = new P();
  inc(p->a);
  inc(p->a);
  int* v = new int[2]();
  inc(v[1]);
  int r = p->a * 10 + v[1];
  delete[] v;
  delete p;
  return r;
}
