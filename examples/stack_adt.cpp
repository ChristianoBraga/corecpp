// Core C++ example, abstract data types. A stack over a dynamic array. The
// public section is the signature, the private section the representation,
// reachable only from the methods of the class. Exit code 42.
class Stack {
private:
  int* items;
  int top;
public:
  Stack(int n) { this->items = new int[n](); this->top = 0; }
  void push(int x) { items[top] = x; top = top + 1; }
  int pop() { top = top - 1; return items[top]; }
  bool empty() { return top == 0; }
  ~Stack() { delete[] items; }
};

int main() {
  Stack* p = new Stack(8);
  p->push(1);
  p->push(41);
  int a = p->pop();
  int b = p->pop();
  if (p->empty()) {
    delete p;
    return a + b;
  }
  delete p;
  return 0;
}
