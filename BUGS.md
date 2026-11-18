Sometimes silently incorrect:

```
 :ty [(132)] dip [(12)] dip
'A a b c d -- 'A c b a d
 :ty [(132)(12)] dip
'A a b c d -- 'A c a b d
```

 :ty [False [or]] dip foldl
'A {`nil ⊕ List({True ⊕ False}) {True ⊕ False} `cons} -- 'B {False}

uhh

similar problem with

fromList : List(Int) -- Set(Int)
         := [ [ `empty [swap insert] ] dip foldl ]

as ands/foldl...


importing lib/list (into examples/set), where `nil has the SAME arity as in examples/set, leads to problems!
... we DO rename tags, so I assume that the lexer state in REPL then tries to
find `nil with the unique based on lib/list, which is properly invisible...
(also our arity clash check may not be working...)

fromList : List(Int) -- Set(Int)
         := [ [ `nil [ swap insert ] ] dip foldl ]

examples/set.piz:18:29: ‘{`nil ⊕
                         Set( Int ) Int Set( Int ) `branch}’ is not an acceptable argument, expected ‘{`nil}’

(problem of not generalizing types when universals are present... aagh)

test/data/fingertree.piz:6:22: ‘{`o}’ is not an acceptable argument, expected ‘{`e}’

```pizarnik
merge : Set(Int) Set(Int) -- Set(Int)
      := [ { `nil^
           & `branch^ (4123) { `nil^
                             & `branch^ (5213) dup2 cmpInt
                                  { `eq^ drop (132) merge [merge] dip2
                                  & `gt^ (14) [`branch merge] dip2
                                  & `lt^ (1243)(56) [`branch merge] dip2
                                  }
                             } `branch
           }
         ]
```

works but

```pizarnik
merge : Set(Int) Set(Int) -- Set(Int)
      := [ { `nil^
           & `branch^ (4123) { `nil^ `branch
                             & `branch^ (5213) dup2 cmpInt
                                  { `eq^ drop (132) merge [merge] dip2
                                  & `gt^ (14) [`branch merge] dip2
                                  & `lt^ (1243)(56) [`branch merge] dip2
                                  } `branch
                             }
           }
         ]
```

yields

```
examples/set.piz:46:54: ‘(ρ₁ ⊃ {`nil, `branch: Set(Int) Int Set(Int)})’, ‘ρ₁’ are disjoint
```
