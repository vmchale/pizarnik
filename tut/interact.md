---
title: Interactivity
author: V. E. McHale
date: 11 Dec. 2026
---

Within the REPL

```pc repl prelude/fn.piz```

`:ty` shows the type of a sequence of atoms

```
 :ty [[drop] dip] dip
'C a b c -- 'C b c
```

and `:i` shows the types of all its prefixes, viz.

```pizarnik
 :i [[drop] dip] dip


        drop : 'A a -- 'A


    [drop] : 'C -- 'C ['A a -- 'A]
    [drop] dip : 'C a b -- 'C b


[[drop] dip] : 'C -- 'C ['A a b -- 'A b]
[[drop] dip] dip : 'C a b c -- 'C b c
```

`pc i` gives information about inferred types in a file, simplified per-branch, e.g. for

```{.pizarnik include="../lib/list.piz" startLine=7 endLine=11}
```

in `lib/list.piz`, `pc i lib/list.piz`

yields

```
foldl
  'B ['B a -- 'B] List(a)
      `nil⁻¹ : 'A 'B ['B a -- 'B]
      `nil⁻¹ drop : 'A 'B
      `cons⁻¹ : 'A 'B ['B a -- 'B] List(a) a
          dup : 'A a -- 'A a a
      `cons⁻¹ [dup] : 'A 'B ['B a -- 'B] List(a) a ['C b -- 'C b b]
      `cons⁻¹ [dup] dip2 : 'A 'B ['B b -- 'B] ['B b -- 'B] List(b) b
      `cons⁻¹ [dup] dip2 (142) : 'A 'B a ['B a -- 'B] ['B a -- 'B] List(a)
          $ : 'A ['A -- 'B] -- 'B
      `cons⁻¹ [dup] dip2 (142) [$] :
          'A 'B a ['B a -- 'B] ['B a -- 'B] List(a) ['C ['C -- 'D] -- 'D]
      `cons⁻¹ [dup] dip2 (142) [$] dip2 : 'B ['B a -- 'B] List(a)
      `cons⁻¹ [dup] dip2 (142) [$] dip2 foldl : 'B


  {`nil⁻¹ drop & `cons⁻¹ [dup] dip2 (142) [$] dip2 foldl} : 'B
```
