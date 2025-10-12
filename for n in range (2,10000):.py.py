
matrix = [[1, 2, 3], 
          [4, 5, 6], 
          [789, 890, 3]]
for i in matrix:
        for each in i:
          print(each,end=' ')
        print()

A = [0]*3
print(A)
for i in range(3):
     A[i] = [0,0,0]
print(A)

n = 5
for i in range(1, n + 1):
    spaces = ' ' * (n - i)  
    stars = '*' * (2 * i - 1) 
    print(spaces + stars)


n = 5
for i in range(1,n+1):
      spaces = ' ' * (n-i)
      stars = "*" * (i*2-1)
      print(spaces+stars)





n = 5  
for i in range(n, 0, -1):  
    spaces = ' ' * (n - i)
    stars = '*' * (2 * i - 1)
    print(spaces + stars)


e = 5
for w in range(n,0,-1):
     wow = ' ' * (e - w)
     loc = '*' * (2 * w - 1)
     print(wow + loc)


s = [[0]*3 for i in range(3)]
print(s)

cat = ['looop','lololo','libral']
word = ['wordc','kisss','piggy']
ioo = [(x+y) for x in word for y in cat ]
print(ioo)

gog = [[12,23,98],
       [98,87,2],
       [990,2,1]]

loop = [[12,445,2],
        [23,23,90],
        [99,12,89]]
loooo = [(x+y)for x in gog for y in loop]
print(loooo)

