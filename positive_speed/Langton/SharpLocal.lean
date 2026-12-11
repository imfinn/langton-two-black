import Langton.SharpCore

/-!
# Finite transitions for a five-row column

A transition records the entry and exit ports, the chronological child
word and the final five-bit mask. A second table handles a continuation
after a return from the right. The local checks below verify that both
tables contain every direct return and are closed under prepending an
advance. Structural induction on the actual excursion then proves coverage
for any finite number of children, without a recursion cutoff.
-/

namespace Langton.BoardUpper.Sharp
open Port

/-- Row zero is the low bit. -/
def maskId (m : Mask) : ℕ :=
  (m a).toNat + 2*(m b).toNat + 4*(m c).toNat + 8*(m d).toNat + 16*(m e).toNat

def maskOfId (i : ℕ) : Mask :=
  pack (i.testBit 0) (i.testBit 1) (i.testBit 2) (i.testBit 3) (i.testBit 4)

theorem maskId_lt (m : Mask) : maskId m < 32 := by
  unfold maskId
  cases m a <;> cases m b <;> cases m c <;> cases m d <;> cases m e <;> decide

theorem maskOfId_maskId (m : Mask) : maskOfId (maskId m) = m := by
  funext x
  unfold maskId maskOfId
  cases x <;> cases m a <;> cases m b <;> cases m c <;> cases m d <;> cases m e <;>
    decide +kernel

-- The row selectors use balanced comparisons. Each literal row has one
-- fixed parity, initial mask and direction of arrival.
private def out0_0 : List (Letter × Word × ℕ) :=
  [((a,b),[],3),
   ((c,d),[],12)]
private def out0_1 : List (Letter × Word × ℕ) :=
  [((c,d),[],13)]
private def out0_2 : List (Letter × Word × ℕ) :=
  [((a,b),[(b,a)],2),
   ((a,d),[(b,c),(b,a),(b,c)],8),
   ((a,d),[(b,c),(b,a),(b,e),(d,c),(d,c),(b,c)],26),
   ((a,d),[(b,c),(b,c)],11),
   ((a,d),[(b,c),(b,e),(d,a),(b,c),(d,c),(b,c)],26),
   ((a,d),[(b,c),(b,e),(d,c),(d,a),(b,c),(b,c)],26),
   ((a,b),[(b,c),(b,e),(d,c),(d,c)],21),
   ((a,b),[(b,e),(d,a)],26),
   ((a,d),[(b,e),(d,c),(b,a),(b,c),(d,c),(b,c)],26),
   ((a,d),[(b,e),(d,c),(b,c),(d,a),(b,c),(b,c)],26),
   ((a,b),[(b,e),(d,c),(b,c),(d,c)],21),
   ((c,d),[],14)]
private def out0_3 : List (Letter × Word × ℕ) :=
  [((c,d),[],15)]
private def out0_4 : List (Letter × Word × ℕ) :=
  [((a,b),[],7),
   ((c,b),[(b,c)],4),
   ((c,b),[(b,e),(d,c)],28)]
private def out0_5 : List (Letter × Word × ℕ) :=
  [((c,d),[(b,a),(b,c),(b,c)],10),
   ((c,b),[(b,a),(b,c),(b,e),(d,c),(d,c)],20),
   ((c,b),[(b,a),(b,e),(d,c),(b,c),(d,c)],20),
   ((c,b),[(b,c)],5),
   ((c,b),[(b,e),(d,a),(b,c),(b,c),(d,c)],20),
   ((c,b),[(b,e),(d,c)],29)]
private def out0_6 : List (Letter × Word × ℕ) :=
  [((a,b),[(b,a)],6),
   ((a,d),[(b,c)],9),
   ((a,b),[(b,e),(d,a)],30),
   ((a,b),[(b,e),(d,c),(d,a)],18),
   ((a,d),[(b,e),(d,c),(d,c),(b,a),(b,c)],24),
   ((a,d),[(b,e),(d,c),(d,c),(b,c)],27),
   ((c,b),[],0)]
private def out0_7 : List (Letter × Word × ℕ) :=
  [((c,b),[],1)]
private def out0_8 : List (Letter × Word × ℕ) :=
  [((a,b),[],11),
   ((c,d),[(d,c)],8),
   ((c,d),[(d,e),(d,c),(d,c),(b,c)],26)]
private def out0_9 : List (Letter × Word × ℕ) :=
  [((c,b),[(d,a)],6),
   ((c,d),[(d,c)],9),
   ((c,b),[(d,e),(d,a)],30),
   ((c,b),[(d,e),(d,c),(d,a)],18),
   ((c,d),[(d,e),(d,c),(d,c),(b,a),(b,c)],24),
   ((c,d),[(d,e),(d,c),(d,c),(b,c)],27)]
private def out0_10 : List (Letter × Word × ℕ) :=
  [((a,b),[(b,a)],10),
   ((a,d),[(b,c),(b,a),(b,c),(d,c),(b,c)],10),
   ((a,b),[(b,c),(b,a),(b,c),(d,c),(b,e),(d,c),(d,c)],20),
   ((a,b),[(b,c),(b,a),(b,c),(d,e),(d,c),(b,c),(d,c)],20),
   ((a,d),[(b,c),(b,a),(b,e)],20),
   ((a,d),[(b,c),(b,c),(d,a),(b,c),(b,c)],10),
   ((a,b),[(b,c),(b,c),(d,a),(b,c),(b,e),(d,c),(d,c)],20),
   ((a,b),[(b,c),(b,c),(d,a),(b,e),(d,c),(b,c),(d,c)],20),
   ((a,b),[(b,c),(b,c),(d,c)],5),
   ((a,b),[(b,c),(b,c),(d,e),(d,a),(b,c),(b,c),(d,c)],20),
   ((a,b),[(b,c),(b,c),(d,e),(d,c)],29),
   ((a,d),[(b,c),(b,e)],23),
   ((a,d),[(b,e)],17),
   ((c,d),[(d,c)],10),
   ((c,b),[(d,e),(d,c),(d,c)],20)]
private def out0_11 : List (Letter × Word × ℕ) :=
  [((c,d),[(d,a),(b,c)],8),
   ((c,d),[(d,a),(b,e),(d,c),(d,c),(b,c)],26),
   ((c,d),[(d,c)],11),
   ((c,d),[(d,e),(d,a),(b,c),(d,c),(b,c)],26),
   ((c,d),[(d,e),(d,c),(d,a),(b,c),(b,c)],26),
   ((c,b),[(d,e),(d,c),(d,c)],21)]
private def out0_12 : List (Letter × Word × ℕ) :=
  [((a,b),[],15),
   ((c,b),[(b,c)],12),
   ((c,d),[(b,e)],18)]
private def out0_13 : List (Letter × Word × ℕ) :=
  [((c,b),[(b,a),(b,c),(b,c),(d,c)],4),
   ((c,b),[(b,a),(b,c),(b,c),(d,e),(d,c)],28),
   ((c,d),[(b,a),(b,c),(b,e)],22),
   ((c,d),[(b,a),(b,e)],16),
   ((c,b),[(b,c)],13),
   ((c,d),[(b,e)],19)]
private def out0_14 : List (Letter × Word × ℕ) :=
  [((a,b),[(b,a)],14),
   ((a,b),[(b,c),(d,a)],2),
   ((a,d),[(b,c),(d,c),(b,a),(b,c)],8),
   ((a,d),[(b,c),(d,c),(b,a),(b,e),(d,c),(d,c),(b,c)],26),
   ((a,d),[(b,c),(d,c),(b,c)],11),
   ((a,d),[(b,c),(d,c),(b,e),(d,a),(b,c),(d,c),(b,c)],26),
   ((a,d),[(b,c),(d,c),(b,e),(d,c),(d,a),(b,c),(b,c)],26),
   ((a,b),[(b,c),(d,c),(b,e),(d,c),(d,c)],21),
   ((a,b),[(b,c),(d,e),(d,a)],26),
   ((a,d),[(b,c),(d,e),(d,c),(b,a),(b,c),(d,c),(b,c)],26),
   ((a,d),[(b,c),(d,e),(d,c),(b,c),(d,a),(b,c),(b,c)],26),
   ((a,b),[(b,c),(d,e),(d,c),(b,c),(d,c)],21),
   ((a,d),[(b,e)],21),
   ((c,b),[],8)]
private def out0_15 : List (Letter × Word × ℕ) :=
  [((c,b),[],9)]
private def out0_16 : List (Letter × Word × ℕ) :=
  [((a,b),[],19),
   ((c,d),[],28),
   ((e,b),[(d,c),(b,c),(d,c)],4),
   ((e,b),[(d,c),(b,c),(d,e),(d,c)],28),
   ((e,d),[(d,c),(b,e)],22),
   ((e,d),[(d,e)],16)]
private def out0_17 : List (Letter × Word × ℕ) :=
  [((c,d),[],29),
   ((e,b),[(d,a)],10),
   ((e,d),[(d,c),(b,a),(b,c),(d,c),(b,c)],10),
   ((e,b),[(d,c),(b,a),(b,c),(d,c),(b,e),(d,c),(d,c)],20),
   ((e,b),[(d,c),(b,a),(b,c),(d,e),(d,c),(b,c),(d,c)],20),
   ((e,d),[(d,c),(b,a),(b,e)],20),
   ((e,d),[(d,c),(b,c),(d,a),(b,c),(b,c)],10),
   ((e,b),[(d,c),(b,c),(d,a),(b,c),(b,e),(d,c),(d,c)],20),
   ((e,b),[(d,c),(b,c),(d,a),(b,e),(d,c),(b,c),(d,c)],20),
   ((e,b),[(d,c),(b,c),(d,c)],5),
   ((e,b),[(d,c),(b,c),(d,e),(d,a),(b,c),(b,c),(d,c)],20),
   ((e,b),[(d,c),(b,c),(d,e),(d,c)],29),
   ((e,d),[(d,c),(b,e)],23),
   ((e,d),[(d,e)],17)]
private def out0_18 : List (Letter × Word × ℕ) :=
  [((a,b),[(b,a)],18),
   ((a,d),[(b,c),(b,a),(b,c)],24),
   ((a,d),[(b,c),(b,c)],27),
   ((c,d),[],30),
   ((e,b),[(d,c)],12),
   ((e,d),[(d,e)],18)]
private def out0_19 : List (Letter × Word × ℕ) :=
  [((c,d),[],31),
   ((e,b),[(d,a),(b,c),(b,c),(d,c)],4),
   ((e,b),[(d,a),(b,c),(b,c),(d,e),(d,c)],28),
   ((e,d),[(d,a),(b,c),(b,e)],22),
   ((e,d),[(d,a),(b,e)],16),
   ((e,b),[(d,c)],13),
   ((e,d),[(d,e)],19)]
private def out0_20 : List (Letter × Word × ℕ) :=
  [((a,b),[],23),
   ((c,b),[(b,c)],20),
   ((e,d),[(d,c),(d,c),(b,c)],10),
   ((e,b),[(d,c),(d,c),(b,e),(d,c),(d,c)],20),
   ((e,b),[(d,c),(d,e),(d,c),(b,c),(d,c)],20),
   ((e,d),[(d,e)],20)]
private def out0_21 : List (Letter × Word × ℕ) :=
  [((c,d),[(b,a),(b,c),(b,c)],26),
   ((c,b),[(b,c)],21),
   ((e,b),[(d,a)],14),
   ((e,b),[(d,c),(d,a)],2),
   ((e,d),[(d,c),(d,c),(b,a),(b,c)],8),
   ((e,d),[(d,c),(d,c),(b,a),(b,e),(d,c),(d,c),(b,c)],26),
   ((e,d),[(d,c),(d,c),(b,c)],11),
   ((e,d),[(d,c),(d,c),(b,e),(d,a),(b,c),(d,c),(b,c)],26),
   ((e,d),[(d,c),(d,c),(b,e),(d,c),(d,a),(b,c),(b,c)],26),
   ((e,b),[(d,c),(d,c),(b,e),(d,c),(d,c)],21),
   ((e,b),[(d,c),(d,e),(d,a)],26),
   ((e,d),[(d,c),(d,e),(d,c),(b,a),(b,c),(d,c),(b,c)],26),
   ((e,d),[(d,c),(d,e),(d,c),(b,c),(d,a),(b,c),(b,c)],26),
   ((e,b),[(d,c),(d,e),(d,c),(b,c),(d,c)],21),
   ((e,d),[(d,e)],21)]
private def out0_22 : List (Letter × Word × ℕ) :=
  [((a,b),[(b,a)],22),
   ((a,d),[(b,c)],25),
   ((c,b),[],16),
   ((e,b),[(d,c),(d,c)],4),
   ((e,b),[(d,c),(d,e),(d,c)],28),
   ((e,d),[(d,e)],22)]
private def out0_23 : List (Letter × Word × ℕ) :=
  [((c,b),[],17),
   ((e,d),[(d,a),(b,c),(d,c),(b,c)],10),
   ((e,b),[(d,a),(b,c),(d,c),(b,e),(d,c),(d,c)],20),
   ((e,b),[(d,a),(b,c),(d,e),(d,c),(b,c),(d,c)],20),
   ((e,d),[(d,a),(b,e)],20),
   ((e,d),[(d,c),(d,a),(b,c),(b,c)],10),
   ((e,b),[(d,c),(d,a),(b,c),(b,e),(d,c),(d,c)],20),
   ((e,b),[(d,c),(d,a),(b,e),(d,c),(b,c),(d,c)],20),
   ((e,b),[(d,c),(d,c)],5),
   ((e,b),[(d,c),(d,e),(d,a),(b,c),(b,c),(d,c)],20),
   ((e,b),[(d,c),(d,e),(d,c)],29),
   ((e,d),[(d,e)],23)]
private def out0_24 : List (Letter × Word × ℕ) :=
  [((a,b),[],27),
   ((c,d),[(d,c)],24),
   ((e,d),[],0)]
private def out0_25 : List (Letter × Word × ℕ) :=
  [((c,b),[(d,a)],22),
   ((c,d),[(d,c)],25),
   ((e,d),[],1)]
private def out0_26 : List (Letter × Word × ℕ) :=
  [((a,b),[(b,a)],26),
   ((a,d),[(b,c),(b,a),(b,c),(d,c),(b,c)],26),
   ((a,d),[(b,c),(b,c),(d,a),(b,c),(b,c)],26),
   ((a,b),[(b,c),(b,c),(d,c)],21),
   ((c,d),[(d,c)],26),
   ((e,d),[],2)]
private def out0_27 : List (Letter × Word × ℕ) :=
  [((c,d),[(d,a),(b,c)],24),
   ((c,d),[(d,c)],27),
   ((e,d),[],3)]
private def out0_28 : List (Letter × Word × ℕ) :=
  [((a,b),[],31),
   ((c,b),[(b,c)],28),
   ((e,d),[],4)]
private def out0_29 : List (Letter × Word × ℕ) :=
  [((c,b),[(b,a),(b,c),(b,c),(d,c)],20),
   ((c,b),[(b,c)],29),
   ((e,d),[],5)]
private def out0_30 : List (Letter × Word × ℕ) :=
  [((a,b),[(b,a)],30),
   ((a,b),[(b,c),(d,a)],18),
   ((a,d),[(b,c),(d,c),(b,a),(b,c)],24),
   ((a,d),[(b,c),(d,c),(b,c)],27),
   ((c,b),[],24),
   ((e,d),[],6)]
private def out0_31 : List (Letter × Word × ℕ) :=
  [((c,b),[],25),
   ((e,d),[],7)]

private def out0 (idx : ℕ) : List (Letter × Word × ℕ) :=
  if idx < 16 then
    if idx < 8 then
      if idx < 4 then
        if idx < 2 then
          if idx < 1 then
            out0_0
          else
            out0_1
        else
          if idx < 3 then
            out0_2
          else
            out0_3
      else
        if idx < 6 then
          if idx < 5 then
            out0_4
          else
            out0_5
        else
          if idx < 7 then
            out0_6
          else
            out0_7
    else
      if idx < 12 then
        if idx < 10 then
          if idx < 9 then
            out0_8
          else
            out0_9
        else
          if idx < 11 then
            out0_10
          else
            out0_11
      else
        if idx < 14 then
          if idx < 13 then
            out0_12
          else
            out0_13
        else
          if idx < 15 then
            out0_14
          else
            out0_15
  else
    if idx < 24 then
      if idx < 20 then
        if idx < 18 then
          if idx < 17 then
            out0_16
          else
            out0_17
        else
          if idx < 19 then
            out0_18
          else
            out0_19
      else
        if idx < 22 then
          if idx < 21 then
            out0_20
          else
            out0_21
        else
          if idx < 23 then
            out0_22
          else
            out0_23
    else
      if idx < 28 then
        if idx < 26 then
          if idx < 25 then
            out0_24
          else
            out0_25
        else
          if idx < 27 then
            out0_26
          else
            out0_27
      else
        if idx < 30 then
          if idx < 29 then
            out0_28
          else
            out0_29
        else
          if idx < 31 then
            out0_30
          else
            out0_31

private def out1_0 : List (Letter × Word × ℕ) :=
  [((b,c),[],6),
   ((d,e),[],24)]
private def out1_1 : List (Letter × Word × ℕ) :=
  [((b,c),[],7),
   ((d,e),[],25)]
private def out1_2 : List (Letter × Word × ℕ) :=
  [((b,a),[(a,b)],2),
   ((b,a),[(a,d),(c,b)],14),
   ((b,e),[(a,d),(c,d)],21),
   ((d,e),[],26)]
private def out1_3 : List (Letter × Word × ℕ) :=
  [((b,a),[],0),
   ((d,e),[],27)]
private def out1_4 : List (Letter × Word × ℕ) :=
  [((b,c),[(c,b)],4),
   ((b,c),[(c,d),(c,b),(c,b),(a,b)],13),
   ((b,e),[(c,d),(c,b),(c,b),(a,d)],19),
   ((b,e),[(c,d),(c,b),(c,d)],16),
   ((b,e),[(c,d),(c,d)],22),
   ((d,e),[],28)]
private def out1_5 : List (Letter × Word × ℕ) :=
  [((b,c),[(c,b)],5),
   ((b,a),[(c,d),(c,b),(c,b)],10),
   ((b,e),[(c,d),(c,b),(c,d)],17),
   ((b,e),[(c,d),(c,d)],23),
   ((d,e),[],29)]
private def out1_6 : List (Letter × Word × ℕ) :=
  [((b,a),[(a,b)],6),
   ((b,c),[(a,d)],9),
   ((d,e),[],30)]
private def out1_7 : List (Letter × Word × ℕ) :=
  [((b,a),[],4),
   ((d,e),[],31)]
private def out1_8 : List (Letter × Word × ℕ) :=
  [((b,c),[],14),
   ((d,a),[(c,b),(a,b),(c,b)],2),
   ((d,a),[(c,b),(a,b),(c,d),(c,b)],14),
   ((d,e),[(c,b),(a,b),(c,d),(c,d)],21),
   ((d,c),[(c,b),(a,d)],11),
   ((d,c),[(c,d)],8)]
private def out1_9 : List (Letter × Word × ℕ) :=
  [((b,c),[],15),
   ((d,a),[(c,b)],6),
   ((d,c),[(c,d)],9)]
private def out1_10 : List (Letter × Word × ℕ) :=
  [((b,a),[(a,b)],10),
   ((b,e),[(a,d)],17),
   ((d,c),[(c,b),(c,b),(a,b)],5),
   ((d,a),[(c,b),(c,b),(a,d),(c,b),(c,b)],10),
   ((d,e),[(c,b),(c,b),(a,d),(c,b),(c,d)],17),
   ((d,e),[(c,b),(c,b),(a,d),(c,d)],23),
   ((d,a),[(c,b),(c,d),(c,b),(a,b),(c,b)],10),
   ((d,e),[(c,b),(c,d),(c,b),(a,b),(c,d)],17),
   ((d,e),[(c,b),(c,d),(c,b),(a,d)],23),
   ((d,e),[(c,b),(c,d),(c,d)],20),
   ((d,c),[(c,d)],10)]
private def out1_11 : List (Letter × Word × ℕ) :=
  [((b,a),[],8),
   ((d,a),[(c,b),(c,b)],2),
   ((d,a),[(c,b),(c,d),(c,b)],14),
   ((d,e),[(c,b),(c,d),(c,d)],21),
   ((d,c),[(c,d)],11)]
private def out1_12 : List (Letter × Word × ℕ) :=
  [((b,c),[(c,b)],12),
   ((b,e),[(c,d)],18),
   ((d,c),[],0)]
private def out1_13 : List (Letter × Word × ℕ) :=
  [((b,c),[(c,b)],13),
   ((b,e),[(c,d)],19),
   ((d,c),[],1)]
private def out1_14 : List (Letter × Word × ℕ) :=
  [((b,a),[(a,b)],14),
   ((b,e),[(a,d)],21),
   ((d,c),[],2)]
private def out1_15 : List (Letter × Word × ℕ) :=
  [((b,a),[],12),
   ((d,c),[],3)]
private def out1_16 : List (Letter × Word × ℕ) :=
  [((b,c),[],22),
   ((d,c),[(e,b),(a,b)],13),
   ((d,e),[(e,b),(a,d)],19),
   ((d,e),[(e,d)],16)]
private def out1_17 : List (Letter × Word × ℕ) :=
  [((b,c),[],23),
   ((d,a),[(e,b)],10),
   ((d,e),[(e,d)],17)]
private def out1_18 : List (Letter × Word × ℕ) :=
  [((b,a),[(a,b)],18),
   ((b,a),[(a,d),(c,b)],30),
   ((b,a),[(a,d),(c,d),(e,b)],6),
   ((b,c),[(a,d),(c,d),(e,d)],9),
   ((d,c),[(e,b)],12),
   ((d,e),[(e,d)],18)]
private def out1_19 : List (Letter × Word × ℕ) :=
  [((b,a),[],16),
   ((d,c),[(e,b)],13),
   ((d,e),[(e,d)],19)]
private def out1_20 : List (Letter × Word × ℕ) :=
  [((b,c),[(c,b)],20),
   ((b,c),[(c,d),(c,b),(c,b),(a,b)],29),
   ((b,c),[(c,d),(c,b),(c,b),(a,d),(e,b)],5),
   ((b,a),[(c,d),(c,b),(c,b),(a,d),(e,d),(c,b),(c,b)],10),
   ((b,e),[(c,d),(c,b),(c,b),(a,d),(e,d),(c,b),(c,d)],17),
   ((b,e),[(c,d),(c,b),(c,b),(a,d),(e,d),(c,d)],23),
   ((b,c),[(c,d),(c,b),(c,d),(e,b),(a,b)],5),
   ((b,a),[(c,d),(c,b),(c,d),(e,b),(a,d),(c,b),(c,b)],10),
   ((b,e),[(c,d),(c,b),(c,d),(e,b),(a,d),(c,b),(c,d)],17),
   ((b,e),[(c,d),(c,b),(c,d),(e,b),(a,d),(c,d)],23),
   ((b,a),[(c,d),(c,b),(c,d),(e,d),(c,b),(a,b),(c,b)],10),
   ((b,e),[(c,d),(c,b),(c,d),(e,d),(c,b),(a,b),(c,d)],17),
   ((b,e),[(c,d),(c,b),(c,d),(e,d),(c,b),(a,d)],23),
   ((b,e),[(c,d),(c,b),(c,d),(e,d),(c,d)],20),
   ((b,c),[(c,d),(c,d),(e,b),(c,b),(a,b)],5),
   ((b,a),[(c,d),(c,d),(e,b),(c,b),(a,d),(c,b),(c,b)],10),
   ((b,e),[(c,d),(c,d),(e,b),(c,b),(a,d),(c,b),(c,d)],17),
   ((b,e),[(c,d),(c,d),(e,b),(c,b),(a,d),(c,d)],23),
   ((b,a),[(c,d),(c,d),(e,b),(c,d),(c,b),(a,b),(c,b)],10),
   ((b,e),[(c,d),(c,d),(e,b),(c,d),(c,b),(a,b),(c,d)],17),
   ((b,e),[(c,d),(c,d),(e,b),(c,d),(c,b),(a,d)],23),
   ((b,e),[(c,d),(c,d),(e,b),(c,d),(c,d)],20),
   ((b,c),[(c,d),(c,d),(e,d)],10),
   ((d,a),[(e,b),(a,b),(c,b)],10),
   ((d,e),[(e,b),(a,b),(c,d)],17),
   ((d,e),[(e,b),(a,d)],23),
   ((d,e),[(e,d)],20)]
private def out1_21 : List (Letter × Word × ℕ) :=
  [((b,c),[(c,b)],21),
   ((b,a),[(c,d),(c,b),(c,b)],26),
   ((b,a),[(c,d),(c,b),(c,d),(e,b)],2),
   ((b,a),[(c,d),(c,b),(c,d),(e,d),(c,b)],14),
   ((b,e),[(c,d),(c,b),(c,d),(e,d),(c,d)],21),
   ((b,a),[(c,d),(c,d),(e,b),(c,b)],2),
   ((b,a),[(c,d),(c,d),(e,b),(c,d),(c,b)],14),
   ((b,e),[(c,d),(c,d),(e,b),(c,d),(c,d)],21),
   ((b,c),[(c,d),(c,d),(e,d)],11),
   ((d,a),[(e,b)],14),
   ((d,e),[(e,d)],21)]
private def out1_22 : List (Letter × Word × ℕ) :=
  [((b,a),[(a,b)],22),
   ((b,c),[(a,d)],25),
   ((d,c),[(e,b),(c,b),(a,b)],13),
   ((d,e),[(e,b),(c,b),(a,d)],19),
   ((d,e),[(e,b),(c,d)],16),
   ((d,e),[(e,d)],22)]
private def out1_23 : List (Letter × Word × ℕ) :=
  [((b,a),[],20),
   ((d,a),[(e,b),(c,b)],10),
   ((d,e),[(e,b),(c,d)],17),
   ((d,e),[(e,d)],23)]
private def out1_24 : List (Letter × Word × ℕ) :=
  [((b,c),[],30),
   ((d,a),[(c,b),(a,b),(c,b)],18),
   ((d,a),[(c,b),(a,b),(c,d),(c,b)],30),
   ((d,a),[(c,b),(a,b),(c,d),(c,d),(e,b)],6),
   ((d,c),[(c,b),(a,b),(c,d),(c,d),(e,d)],9),
   ((d,c),[(c,b),(a,d)],27),
   ((d,c),[(c,d)],24)]
private def out1_25 : List (Letter × Word × ℕ) :=
  [((b,c),[],31),
   ((d,a),[(c,b)],22),
   ((d,c),[(c,d)],25)]
private def out1_26 : List (Letter × Word × ℕ) :=
  [((b,a),[(a,b)],26),
   ((b,a),[(a,d),(e,b)],2),
   ((b,a),[(a,d),(e,d),(c,b)],14),
   ((b,e),[(a,d),(e,d),(c,d)],21),
   ((d,c),[(c,b),(c,b),(a,b)],21),
   ((d,a),[(c,b),(c,b),(a,d),(c,b),(c,b)],26),
   ((d,a),[(c,b),(c,b),(a,d),(c,b),(c,d),(e,b)],2),
   ((d,a),[(c,b),(c,b),(a,d),(c,b),(c,d),(e,d),(c,b)],14),
   ((d,e),[(c,b),(c,b),(a,d),(c,b),(c,d),(e,d),(c,d)],21),
   ((d,a),[(c,b),(c,b),(a,d),(c,d),(e,b),(c,b)],2),
   ((d,a),[(c,b),(c,b),(a,d),(c,d),(e,b),(c,d),(c,b)],14),
   ((d,e),[(c,b),(c,b),(a,d),(c,d),(e,b),(c,d),(c,d)],21),
   ((d,c),[(c,b),(c,b),(a,d),(c,d),(e,d)],11),
   ((d,a),[(c,b),(c,d),(c,b),(a,b),(c,b)],26),
   ((d,a),[(c,b),(c,d),(c,b),(a,b),(c,d),(e,b)],2),
   ((d,a),[(c,b),(c,d),(c,b),(a,b),(c,d),(e,d),(c,b)],14),
   ((d,e),[(c,b),(c,d),(c,b),(a,b),(c,d),(e,d),(c,d)],21),
   ((d,a),[(c,b),(c,d),(c,b),(a,d),(e,b),(c,b)],2),
   ((d,a),[(c,b),(c,d),(c,b),(a,d),(e,b),(c,d),(c,b)],14),
   ((d,e),[(c,b),(c,d),(c,b),(a,d),(e,b),(c,d),(c,d)],21),
   ((d,c),[(c,b),(c,d),(c,b),(a,d),(e,d)],11),
   ((d,a),[(c,b),(c,d),(c,d),(e,b),(a,b),(c,b)],2),
   ((d,a),[(c,b),(c,d),(c,d),(e,b),(a,b),(c,d),(c,b)],14),
   ((d,e),[(c,b),(c,d),(c,d),(e,b),(a,b),(c,d),(c,d)],21),
   ((d,c),[(c,b),(c,d),(c,d),(e,b),(a,d)],11),
   ((d,c),[(c,b),(c,d),(c,d),(e,d)],8),
   ((d,c),[(c,d)],26)]
private def out1_27 : List (Letter × Word × ℕ) :=
  [((b,a),[],24),
   ((d,a),[(c,b),(c,b)],18),
   ((d,a),[(c,b),(c,d),(c,b)],30),
   ((d,a),[(c,b),(c,d),(c,d),(e,b)],6),
   ((d,c),[(c,b),(c,d),(c,d),(e,d)],9),
   ((d,c),[(c,d)],27)]
private def out1_28 : List (Letter × Word × ℕ) :=
  [((b,c),[(c,b)],28),
   ((b,c),[(c,d),(e,b)],4),
   ((b,c),[(c,d),(e,d),(c,b),(c,b),(a,b)],13),
   ((b,e),[(c,d),(e,d),(c,b),(c,b),(a,d)],19),
   ((b,e),[(c,d),(e,d),(c,b),(c,d)],16),
   ((b,e),[(c,d),(e,d),(c,d)],22),
   ((d,c),[],16)]
private def out1_29 : List (Letter × Word × ℕ) :=
  [((b,c),[(c,b)],29),
   ((b,c),[(c,d),(e,b)],5),
   ((b,a),[(c,d),(e,d),(c,b),(c,b)],10),
   ((b,e),[(c,d),(e,d),(c,b),(c,d)],17),
   ((b,e),[(c,d),(e,d),(c,d)],23),
   ((d,c),[],17)]
private def out1_30 : List (Letter × Word × ℕ) :=
  [((b,a),[(a,b)],30),
   ((b,a),[(a,d),(e,b)],6),
   ((b,c),[(a,d),(e,d)],9),
   ((d,c),[],18)]
private def out1_31 : List (Letter × Word × ℕ) :=
  [((b,a),[],28),
   ((d,c),[],19)]

private def out1 (idx : ℕ) : List (Letter × Word × ℕ) :=
  if idx < 16 then
    if idx < 8 then
      if idx < 4 then
        if idx < 2 then
          if idx < 1 then
            out1_0
          else
            out1_1
        else
          if idx < 3 then
            out1_2
          else
            out1_3
      else
        if idx < 6 then
          if idx < 5 then
            out1_4
          else
            out1_5
        else
          if idx < 7 then
            out1_6
          else
            out1_7
    else
      if idx < 12 then
        if idx < 10 then
          if idx < 9 then
            out1_8
          else
            out1_9
        else
          if idx < 11 then
            out1_10
          else
            out1_11
      else
        if idx < 14 then
          if idx < 13 then
            out1_12
          else
            out1_13
        else
          if idx < 15 then
            out1_14
          else
            out1_15
  else
    if idx < 24 then
      if idx < 20 then
        if idx < 18 then
          if idx < 17 then
            out1_16
          else
            out1_17
        else
          if idx < 19 then
            out1_18
          else
            out1_19
      else
        if idx < 22 then
          if idx < 21 then
            out1_20
          else
            out1_21
        else
          if idx < 23 then
            out1_22
          else
            out1_23
    else
      if idx < 28 then
        if idx < 26 then
          if idx < 25 then
            out1_24
          else
            out1_25
        else
          if idx < 27 then
            out1_26
          else
            out1_27
      else
        if idx < 30 then
          if idx < 29 then
            out1_28
          else
            out1_29
        else
          if idx < 31 then
            out1_30
          else
            out1_31

private def back0_0 : List (Letter × Word × ℕ) :=
  [((c,d),[(b,c)],10),
   ((c,b),[(b,e),(d,c),(d,c)],20),
   ((e,b),[(d,c),(b,c),(d,c)],20)]
private def back0_1 : List (Letter × Word × ℕ) :=
  [((a,b),[],2),
   ((c,d),[(b,a),(b,c)],8),
   ((c,d),[(b,a),(b,e),(d,c),(d,c),(b,c)],26),
   ((c,d),[(b,c)],11),
   ((c,d),[(b,e),(d,a),(b,c),(d,c),(b,c)],26),
   ((c,d),[(b,e),(d,c),(d,a),(b,c),(b,c)],26),
   ((c,b),[(b,e),(d,c),(d,c)],21),
   ((e,b),[(d,a)],26),
   ((e,d),[(d,c),(b,a),(b,c),(d,c),(b,c)],26),
   ((e,d),[(d,c),(b,c),(d,a),(b,c),(b,c)],26),
   ((e,b),[(d,c),(b,c),(d,c)],21)]
private def back0_2 : List (Letter × Word × ℕ) :=
  [((c,b),[],4),
   ((e,b),[(d,c)],28)]
private def back0_3 : List (Letter × Word × ℕ) :=
  [((a,d),[(b,c),(b,c)],10),
   ((a,b),[(b,c),(b,e),(d,c),(d,c)],20),
   ((a,b),[(b,e),(d,c),(b,c),(d,c)],20),
   ((c,b),[],5),
   ((e,b),[(d,a),(b,c),(b,c),(d,c)],20),
   ((e,b),[(d,c)],29)]
private def back0_4 : List (Letter × Word × ℕ) :=
  [((c,d),[],8),
   ((e,d),[(d,c),(d,c),(b,c)],26)]
private def back0_5 : List (Letter × Word × ℕ) :=
  [((a,b),[],6),
   ((c,d),[],9),
   ((e,b),[(d,a)],30),
   ((e,b),[(d,c),(d,a)],18),
   ((e,d),[(d,c),(d,c),(b,a),(b,c)],24),
   ((e,d),[(d,c),(d,c),(b,c)],27)]
private def back0_6 : List (Letter × Word × ℕ) :=
  [((c,d),[],10),
   ((e,b),[(d,c),(d,c)],20)]
private def back0_7 : List (Letter × Word × ℕ) :=
  [((a,d),[(b,c)],8),
   ((a,d),[(b,e),(d,c),(d,c),(b,c)],26),
   ((c,d),[],11),
   ((e,d),[(d,a),(b,c),(d,c),(b,c)],26),
   ((e,d),[(d,c),(d,a),(b,c),(b,c)],26),
   ((e,b),[(d,c),(d,c)],21)]
private def back0_8 : List (Letter × Word × ℕ) :=
  [((c,b),[(b,c),(d,c)],4),
   ((c,b),[(b,c),(d,e),(d,c)],28),
   ((c,d),[(b,e)],22),
   ((e,d),[],16)]
private def back0_9 : List (Letter × Word × ℕ) :=
  [((a,b),[],10),
   ((c,d),[(b,a),(b,c),(d,c),(b,c)],10),
   ((c,b),[(b,a),(b,c),(d,c),(b,e),(d,c),(d,c)],20),
   ((c,b),[(b,a),(b,c),(d,e),(d,c),(b,c),(d,c)],20),
   ((c,d),[(b,a),(b,e)],20),
   ((c,d),[(b,c),(d,a),(b,c),(b,c)],10),
   ((c,b),[(b,c),(d,a),(b,c),(b,e),(d,c),(d,c)],20),
   ((c,b),[(b,c),(d,a),(b,e),(d,c),(b,c),(d,c)],20),
   ((c,b),[(b,c),(d,c)],5),
   ((c,b),[(b,c),(d,e),(d,a),(b,c),(b,c),(d,c)],20),
   ((c,b),[(b,c),(d,e),(d,c)],29),
   ((c,d),[(b,e)],23),
   ((e,d),[],17)]
private def back0_10 : List (Letter × Word × ℕ) :=
  [((c,b),[],12),
   ((e,d),[],18)]
private def back0_11 : List (Letter × Word × ℕ) :=
  [((a,b),[(b,c),(b,c),(d,c)],4),
   ((a,b),[(b,c),(b,c),(d,e),(d,c)],28),
   ((a,d),[(b,c),(b,e)],22),
   ((a,d),[(b,e)],16),
   ((c,b),[],13),
   ((e,d),[],19)]
private def back0_12 : List (Letter × Word × ℕ) :=
  [((c,d),[(d,c),(b,c)],10),
   ((c,b),[(d,c),(b,e),(d,c),(d,c)],20),
   ((c,b),[(d,e),(d,c),(b,c),(d,c)],20),
   ((e,d),[],20)]
private def back0_13 : List (Letter × Word × ℕ) :=
  [((a,b),[],14),
   ((c,b),[(d,a)],2),
   ((c,d),[(d,c),(b,a),(b,c)],8),
   ((c,d),[(d,c),(b,a),(b,e),(d,c),(d,c),(b,c)],26),
   ((c,d),[(d,c),(b,c)],11),
   ((c,d),[(d,c),(b,e),(d,a),(b,c),(d,c),(b,c)],26),
   ((c,d),[(d,c),(b,e),(d,c),(d,a),(b,c),(b,c)],26),
   ((c,b),[(d,c),(b,e),(d,c),(d,c)],21),
   ((c,b),[(d,e),(d,a)],26),
   ((c,d),[(d,e),(d,c),(b,a),(b,c),(d,c),(b,c)],26),
   ((c,d),[(d,e),(d,c),(b,c),(d,a),(b,c),(b,c)],26),
   ((c,b),[(d,e),(d,c),(b,c),(d,c)],21),
   ((e,d),[],21)]
private def back0_14 : List (Letter × Word × ℕ) :=
  [((c,b),[(d,c)],4),
   ((c,b),[(d,e),(d,c)],28),
   ((e,d),[],22)]
private def back0_15 : List (Letter × Word × ℕ) :=
  [((a,d),[(b,c),(d,c),(b,c)],10),
   ((a,b),[(b,c),(d,c),(b,e),(d,c),(d,c)],20),
   ((a,b),[(b,c),(d,e),(d,c),(b,c),(d,c)],20),
   ((a,d),[(b,e)],20),
   ((c,d),[(d,a),(b,c),(b,c)],10),
   ((c,b),[(d,a),(b,c),(b,e),(d,c),(d,c)],20),
   ((c,b),[(d,a),(b,e),(d,c),(b,c),(d,c)],20),
   ((c,b),[(d,c)],5),
   ((c,b),[(d,e),(d,a),(b,c),(b,c),(d,c)],20),
   ((c,b),[(d,e),(d,c)],29),
   ((e,d),[],23)]
private def back0_16 : List (Letter × Word × ℕ) :=
  [((c,d),[(b,c)],26)]
private def back0_17 : List (Letter × Word × ℕ) :=
  [((a,b),[],18),
   ((c,d),[(b,a),(b,c)],24),
   ((c,d),[(b,c)],27)]
private def back0_18 : List (Letter × Word × ℕ) :=
  [((c,b),[],20)]
private def back0_19 : List (Letter × Word × ℕ) :=
  [((a,d),[(b,c),(b,c)],26),
   ((c,b),[],21)]
private def back0_20 : List (Letter × Word × ℕ) :=
  [((c,d),[],24)]
private def back0_21 : List (Letter × Word × ℕ) :=
  [((a,b),[],22),
   ((c,d),[],25)]
private def back0_22 : List (Letter × Word × ℕ) :=
  [((c,d),[],26)]
private def back0_23 : List (Letter × Word × ℕ) :=
  [((a,d),[(b,c)],24),
   ((c,d),[],27)]
private def back0_24 : List (Letter × Word × ℕ) :=
  [((c,b),[(b,c),(d,c)],20)]
private def back0_25 : List (Letter × Word × ℕ) :=
  [((a,b),[],26),
   ((c,d),[(b,a),(b,c),(d,c),(b,c)],26),
   ((c,d),[(b,c),(d,a),(b,c),(b,c)],26),
   ((c,b),[(b,c),(d,c)],21)]
private def back0_26 : List (Letter × Word × ℕ) :=
  [((c,b),[],28)]
private def back0_27 : List (Letter × Word × ℕ) :=
  [((a,b),[(b,c),(b,c),(d,c)],20),
   ((c,b),[],29)]
private def back0_28 : List (Letter × Word × ℕ) :=
  [((c,d),[(d,c),(b,c)],26)]
private def back0_29 : List (Letter × Word × ℕ) :=
  [((a,b),[],30),
   ((c,b),[(d,a)],18),
   ((c,d),[(d,c),(b,a),(b,c)],24),
   ((c,d),[(d,c),(b,c)],27)]
private def back0_30 : List (Letter × Word × ℕ) :=
  [((c,b),[(d,c)],20)]
private def back0_31 : List (Letter × Word × ℕ) :=
  [((a,d),[(b,c),(d,c),(b,c)],26),
   ((c,d),[(d,a),(b,c),(b,c)],26),
   ((c,b),[(d,c)],21)]

private def back0 (idx : ℕ) : List (Letter × Word × ℕ) :=
  if idx < 16 then
    if idx < 8 then
      if idx < 4 then
        if idx < 2 then
          if idx < 1 then
            back0_0
          else
            back0_1
        else
          if idx < 3 then
            back0_2
          else
            back0_3
      else
        if idx < 6 then
          if idx < 5 then
            back0_4
          else
            back0_5
        else
          if idx < 7 then
            back0_6
          else
            back0_7
    else
      if idx < 12 then
        if idx < 10 then
          if idx < 9 then
            back0_8
          else
            back0_9
        else
          if idx < 11 then
            back0_10
          else
            back0_11
      else
        if idx < 14 then
          if idx < 13 then
            back0_12
          else
            back0_13
        else
          if idx < 15 then
            back0_14
          else
            back0_15
  else
    if idx < 24 then
      if idx < 20 then
        if idx < 18 then
          if idx < 17 then
            back0_16
          else
            back0_17
        else
          if idx < 19 then
            back0_18
          else
            back0_19
      else
        if idx < 22 then
          if idx < 21 then
            back0_20
          else
            back0_21
        else
          if idx < 23 then
            back0_22
          else
            back0_23
    else
      if idx < 28 then
        if idx < 26 then
          if idx < 25 then
            back0_24
          else
            back0_25
        else
          if idx < 27 then
            back0_26
          else
            back0_27
      else
        if idx < 30 then
          if idx < 29 then
            back0_28
          else
            back0_29
        else
          if idx < 31 then
            back0_30
          else
            back0_31

private def back1_0 : List (Letter × Word × ℕ) :=
  [((b,c),[(a,b)],5),
   ((b,a),[(a,d),(c,b),(c,b)],10),
   ((b,e),[(a,d),(c,b),(c,d)],17),
   ((b,e),[(a,d),(c,d)],23),
   ((d,a),[(c,b),(a,b),(c,b)],10),
   ((d,e),[(c,b),(a,b),(c,d)],17),
   ((d,e),[(c,b),(a,d)],23),
   ((d,e),[(c,d)],20)]
private def back1_1 : List (Letter × Word × ℕ) :=
  [((b,a),[],2),
   ((d,a),[(c,b)],14),
   ((d,e),[(c,d)],21)]
private def back1_2 : List (Letter × Word × ℕ) :=
  [((b,c),[],4),
   ((d,c),[(c,b),(c,b),(a,b)],13),
   ((d,e),[(c,b),(c,b),(a,d)],19),
   ((d,e),[(c,b),(c,d)],16),
   ((d,e),[(c,d)],22)]
private def back1_3 : List (Letter × Word × ℕ) :=
  [((b,c),[],5),
   ((d,a),[(c,b),(c,b)],10),
   ((d,e),[(c,b),(c,d)],17),
   ((d,e),[(c,d)],23)]
private def back1_4 : List (Letter × Word × ℕ) :=
  [((b,a),[(a,b),(c,b)],2),
   ((b,a),[(a,b),(c,d),(c,b)],14),
   ((b,e),[(a,b),(c,d),(c,d)],21),
   ((b,c),[(a,d)],11),
   ((d,c),[],8)]
private def back1_5 : List (Letter × Word × ℕ) :=
  [((b,a),[],6),
   ((d,c),[],9)]
private def back1_6 : List (Letter × Word × ℕ) :=
  [((b,c),[(c,b),(a,b)],5),
   ((b,a),[(c,b),(a,d),(c,b),(c,b)],10),
   ((b,e),[(c,b),(a,d),(c,b),(c,d)],17),
   ((b,e),[(c,b),(a,d),(c,d)],23),
   ((b,a),[(c,d),(c,b),(a,b),(c,b)],10),
   ((b,e),[(c,d),(c,b),(a,b),(c,d)],17),
   ((b,e),[(c,d),(c,b),(a,d)],23),
   ((b,e),[(c,d),(c,d)],20),
   ((d,c),[],10)]
private def back1_7 : List (Letter × Word × ℕ) :=
  [((b,a),[(c,b)],2),
   ((b,a),[(c,d),(c,b)],14),
   ((b,e),[(c,d),(c,d)],21),
   ((d,c),[],11)]
private def back1_8 : List (Letter × Word × ℕ) :=
  [((b,c),[(a,b)],13),
   ((b,e),[(a,d)],19),
   ((d,e),[],16)]
private def back1_9 : List (Letter × Word × ℕ) :=
  [((b,a),[],10),
   ((d,e),[],17)]
private def back1_10 : List (Letter × Word × ℕ) :=
  [((b,c),[],12),
   ((d,e),[],18)]
private def back1_11 : List (Letter × Word × ℕ) :=
  [((b,c),[],13),
   ((d,e),[],19)]
private def back1_12 : List (Letter × Word × ℕ) :=
  [((b,a),[(a,b),(c,b)],10),
   ((b,e),[(a,b),(c,d)],17),
   ((b,e),[(a,d)],23),
   ((d,e),[],20)]
private def back1_13 : List (Letter × Word × ℕ) :=
  [((b,a),[],14),
   ((d,e),[],21)]
private def back1_14 : List (Letter × Word × ℕ) :=
  [((b,c),[(c,b),(a,b)],13),
   ((b,e),[(c,b),(a,d)],19),
   ((b,e),[(c,d)],16),
   ((d,e),[],22)]
private def back1_15 : List (Letter × Word × ℕ) :=
  [((b,a),[(c,b)],10),
   ((b,e),[(c,d)],17),
   ((d,e),[],23)]
private def back1_16 : List (Letter × Word × ℕ) :=
  [((b,c),[(a,b)],21),
   ((b,a),[(a,d),(c,b),(c,b)],26),
   ((b,a),[(a,d),(c,b),(c,d),(e,b)],2),
   ((b,a),[(a,d),(c,b),(c,d),(e,d),(c,b)],14),
   ((b,e),[(a,d),(c,b),(c,d),(e,d),(c,d)],21),
   ((b,a),[(a,d),(c,d),(e,b),(c,b)],2),
   ((b,a),[(a,d),(c,d),(e,b),(c,d),(c,b)],14),
   ((b,e),[(a,d),(c,d),(e,b),(c,d),(c,d)],21),
   ((b,c),[(a,d),(c,d),(e,d)],11),
   ((d,a),[(c,b),(a,b),(c,b)],26),
   ((d,a),[(c,b),(a,b),(c,d),(e,b)],2),
   ((d,a),[(c,b),(a,b),(c,d),(e,d),(c,b)],14),
   ((d,e),[(c,b),(a,b),(c,d),(e,d),(c,d)],21),
   ((d,a),[(c,b),(a,d),(e,b),(c,b)],2),
   ((d,a),[(c,b),(a,d),(e,b),(c,d),(c,b)],14),
   ((d,e),[(c,b),(a,d),(e,b),(c,d),(c,d)],21),
   ((d,c),[(c,b),(a,d),(e,d)],11),
   ((d,a),[(c,d),(e,b),(a,b),(c,b)],2),
   ((d,a),[(c,d),(e,b),(a,b),(c,d),(c,b)],14),
   ((d,e),[(c,d),(e,b),(a,b),(c,d),(c,d)],21),
   ((d,c),[(c,d),(e,b),(a,d)],11),
   ((d,c),[(c,d),(e,d)],8)]
private def back1_17 : List (Letter × Word × ℕ) :=
  [((b,a),[],18),
   ((d,a),[(c,b)],30),
   ((d,a),[(c,d),(e,b)],6),
   ((d,c),[(c,d),(e,d)],9)]
private def back1_18 : List (Letter × Word × ℕ) :=
  [((b,c),[],20),
   ((d,c),[(c,b),(c,b),(a,b)],29),
   ((d,c),[(c,b),(c,b),(a,d),(e,b)],5),
   ((d,a),[(c,b),(c,b),(a,d),(e,d),(c,b),(c,b)],10),
   ((d,e),[(c,b),(c,b),(a,d),(e,d),(c,b),(c,d)],17),
   ((d,e),[(c,b),(c,b),(a,d),(e,d),(c,d)],23),
   ((d,c),[(c,b),(c,d),(e,b),(a,b)],5),
   ((d,a),[(c,b),(c,d),(e,b),(a,d),(c,b),(c,b)],10),
   ((d,e),[(c,b),(c,d),(e,b),(a,d),(c,b),(c,d)],17),
   ((d,e),[(c,b),(c,d),(e,b),(a,d),(c,d)],23),
   ((d,a),[(c,b),(c,d),(e,d),(c,b),(a,b),(c,b)],10),
   ((d,e),[(c,b),(c,d),(e,d),(c,b),(a,b),(c,d)],17),
   ((d,e),[(c,b),(c,d),(e,d),(c,b),(a,d)],23),
   ((d,e),[(c,b),(c,d),(e,d),(c,d)],20),
   ((d,c),[(c,d),(e,b),(c,b),(a,b)],5),
   ((d,a),[(c,d),(e,b),(c,b),(a,d),(c,b),(c,b)],10),
   ((d,e),[(c,d),(e,b),(c,b),(a,d),(c,b),(c,d)],17),
   ((d,e),[(c,d),(e,b),(c,b),(a,d),(c,d)],23),
   ((d,a),[(c,d),(e,b),(c,d),(c,b),(a,b),(c,b)],10),
   ((d,e),[(c,d),(e,b),(c,d),(c,b),(a,b),(c,d)],17),
   ((d,e),[(c,d),(e,b),(c,d),(c,b),(a,d)],23),
   ((d,e),[(c,d),(e,b),(c,d),(c,d)],20),
   ((d,c),[(c,d),(e,d)],10)]
private def back1_19 : List (Letter × Word × ℕ) :=
  [((b,c),[],21),
   ((d,a),[(c,b),(c,b)],26),
   ((d,a),[(c,b),(c,d),(e,b)],2),
   ((d,a),[(c,b),(c,d),(e,d),(c,b)],14),
   ((d,e),[(c,b),(c,d),(e,d),(c,d)],21),
   ((d,a),[(c,d),(e,b),(c,b)],2),
   ((d,a),[(c,d),(e,b),(c,d),(c,b)],14),
   ((d,e),[(c,d),(e,b),(c,d),(c,d)],21),
   ((d,c),[(c,d),(e,d)],11)]
private def back1_20 : List (Letter × Word × ℕ) :=
  [((b,a),[(a,b),(c,b)],18),
   ((b,a),[(a,b),(c,d),(c,b)],30),
   ((b,a),[(a,b),(c,d),(c,d),(e,b)],6),
   ((b,c),[(a,b),(c,d),(c,d),(e,d)],9),
   ((b,c),[(a,d)],27),
   ((d,c),[],24)]
private def back1_21 : List (Letter × Word × ℕ) :=
  [((b,a),[],22),
   ((d,c),[],25)]
private def back1_22 : List (Letter × Word × ℕ) :=
  [((b,c),[(c,b),(a,b)],21),
   ((b,a),[(c,b),(a,d),(c,b),(c,b)],26),
   ((b,a),[(c,b),(a,d),(c,b),(c,d),(e,b)],2),
   ((b,a),[(c,b),(a,d),(c,b),(c,d),(e,d),(c,b)],14),
   ((b,e),[(c,b),(a,d),(c,b),(c,d),(e,d),(c,d)],21),
   ((b,a),[(c,b),(a,d),(c,d),(e,b),(c,b)],2),
   ((b,a),[(c,b),(a,d),(c,d),(e,b),(c,d),(c,b)],14),
   ((b,e),[(c,b),(a,d),(c,d),(e,b),(c,d),(c,d)],21),
   ((b,c),[(c,b),(a,d),(c,d),(e,d)],11),
   ((b,a),[(c,d),(c,b),(a,b),(c,b)],26),
   ((b,a),[(c,d),(c,b),(a,b),(c,d),(e,b)],2),
   ((b,a),[(c,d),(c,b),(a,b),(c,d),(e,d),(c,b)],14),
   ((b,e),[(c,d),(c,b),(a,b),(c,d),(e,d),(c,d)],21),
   ((b,a),[(c,d),(c,b),(a,d),(e,b),(c,b)],2),
   ((b,a),[(c,d),(c,b),(a,d),(e,b),(c,d),(c,b)],14),
   ((b,e),[(c,d),(c,b),(a,d),(e,b),(c,d),(c,d)],21),
   ((b,c),[(c,d),(c,b),(a,d),(e,d)],11),
   ((b,a),[(c,d),(c,d),(e,b),(a,b),(c,b)],2),
   ((b,a),[(c,d),(c,d),(e,b),(a,b),(c,d),(c,b)],14),
   ((b,e),[(c,d),(c,d),(e,b),(a,b),(c,d),(c,d)],21),
   ((b,c),[(c,d),(c,d),(e,b),(a,d)],11),
   ((b,c),[(c,d),(c,d),(e,d)],8),
   ((d,c),[],26)]
private def back1_23 : List (Letter × Word × ℕ) :=
  [((b,a),[(c,b)],18),
   ((b,a),[(c,d),(c,b)],30),
   ((b,a),[(c,d),(c,d),(e,b)],6),
   ((b,c),[(c,d),(c,d),(e,d)],9),
   ((d,c),[],27)]
private def back1_24 : List (Letter × Word × ℕ) :=
  [((b,c),[(a,b)],29),
   ((b,c),[(a,d),(e,b)],5),
   ((b,a),[(a,d),(e,d),(c,b),(c,b)],10),
   ((b,e),[(a,d),(e,d),(c,b),(c,d)],17),
   ((b,e),[(a,d),(e,d),(c,d)],23),
   ((d,c),[(e,b),(a,b)],5),
   ((d,a),[(e,b),(a,d),(c,b),(c,b)],10),
   ((d,e),[(e,b),(a,d),(c,b),(c,d)],17),
   ((d,e),[(e,b),(a,d),(c,d)],23),
   ((d,a),[(e,d),(c,b),(a,b),(c,b)],10),
   ((d,e),[(e,d),(c,b),(a,b),(c,d)],17),
   ((d,e),[(e,d),(c,b),(a,d)],23),
   ((d,e),[(e,d),(c,d)],20)]
private def back1_25 : List (Letter × Word × ℕ) :=
  [((b,a),[],26),
   ((d,a),[(e,b)],2),
   ((d,a),[(e,d),(c,b)],14),
   ((d,e),[(e,d),(c,d)],21)]
private def back1_26 : List (Letter × Word × ℕ) :=
  [((b,c),[],28),
   ((d,c),[(e,b)],4),
   ((d,c),[(e,d),(c,b),(c,b),(a,b)],13),
   ((d,e),[(e,d),(c,b),(c,b),(a,d)],19),
   ((d,e),[(e,d),(c,b),(c,d)],16),
   ((d,e),[(e,d),(c,d)],22)]
private def back1_27 : List (Letter × Word × ℕ) :=
  [((b,c),[],29),
   ((d,c),[(e,b)],5),
   ((d,a),[(e,d),(c,b),(c,b)],10),
   ((d,e),[(e,d),(c,b),(c,d)],17),
   ((d,e),[(e,d),(c,d)],23)]
private def back1_28 : List (Letter × Word × ℕ) :=
  [((b,a),[(a,b),(c,b)],26),
   ((b,a),[(a,b),(c,d),(e,b)],2),
   ((b,a),[(a,b),(c,d),(e,d),(c,b)],14),
   ((b,e),[(a,b),(c,d),(e,d),(c,d)],21),
   ((b,a),[(a,d),(e,b),(c,b)],2),
   ((b,a),[(a,d),(e,b),(c,d),(c,b)],14),
   ((b,e),[(a,d),(e,b),(c,d),(c,d)],21),
   ((b,c),[(a,d),(e,d)],11),
   ((d,a),[(e,b),(a,b),(c,b)],2),
   ((d,a),[(e,b),(a,b),(c,d),(c,b)],14),
   ((d,e),[(e,b),(a,b),(c,d),(c,d)],21),
   ((d,c),[(e,b),(a,d)],11),
   ((d,c),[(e,d)],8)]
private def back1_29 : List (Letter × Word × ℕ) :=
  [((b,a),[],30),
   ((d,a),[(e,b)],6),
   ((d,c),[(e,d)],9)]
private def back1_30 : List (Letter × Word × ℕ) :=
  [((b,c),[(c,b),(a,b)],29),
   ((b,c),[(c,b),(a,d),(e,b)],5),
   ((b,a),[(c,b),(a,d),(e,d),(c,b),(c,b)],10),
   ((b,e),[(c,b),(a,d),(e,d),(c,b),(c,d)],17),
   ((b,e),[(c,b),(a,d),(e,d),(c,d)],23),
   ((b,c),[(c,d),(e,b),(a,b)],5),
   ((b,a),[(c,d),(e,b),(a,d),(c,b),(c,b)],10),
   ((b,e),[(c,d),(e,b),(a,d),(c,b),(c,d)],17),
   ((b,e),[(c,d),(e,b),(a,d),(c,d)],23),
   ((b,a),[(c,d),(e,d),(c,b),(a,b),(c,b)],10),
   ((b,e),[(c,d),(e,d),(c,b),(a,b),(c,d)],17),
   ((b,e),[(c,d),(e,d),(c,b),(a,d)],23),
   ((b,e),[(c,d),(e,d),(c,d)],20),
   ((d,c),[(e,b),(c,b),(a,b)],5),
   ((d,a),[(e,b),(c,b),(a,d),(c,b),(c,b)],10),
   ((d,e),[(e,b),(c,b),(a,d),(c,b),(c,d)],17),
   ((d,e),[(e,b),(c,b),(a,d),(c,d)],23),
   ((d,a),[(e,b),(c,d),(c,b),(a,b),(c,b)],10),
   ((d,e),[(e,b),(c,d),(c,b),(a,b),(c,d)],17),
   ((d,e),[(e,b),(c,d),(c,b),(a,d)],23),
   ((d,e),[(e,b),(c,d),(c,d)],20),
   ((d,c),[(e,d)],10)]
private def back1_31 : List (Letter × Word × ℕ) :=
  [((b,a),[(c,b)],26),
   ((b,a),[(c,d),(e,b)],2),
   ((b,a),[(c,d),(e,d),(c,b)],14),
   ((b,e),[(c,d),(e,d),(c,d)],21),
   ((d,a),[(e,b),(c,b)],2),
   ((d,a),[(e,b),(c,d),(c,b)],14),
   ((d,e),[(e,b),(c,d),(c,d)],21),
   ((d,c),[(e,d)],11)]

private def back1 (idx : ℕ) : List (Letter × Word × ℕ) :=
  if idx < 16 then
    if idx < 8 then
      if idx < 4 then
        if idx < 2 then
          if idx < 1 then
            back1_0
          else
            back1_1
        else
          if idx < 3 then
            back1_2
          else
            back1_3
      else
        if idx < 6 then
          if idx < 5 then
            back1_4
          else
            back1_5
        else
          if idx < 7 then
            back1_6
          else
            back1_7
    else
      if idx < 12 then
        if idx < 10 then
          if idx < 9 then
            back1_8
          else
            back1_9
        else
          if idx < 11 then
            back1_10
          else
            back1_11
      else
        if idx < 14 then
          if idx < 13 then
            back1_12
          else
            back1_13
        else
          if idx < 15 then
            back1_14
          else
            back1_15
  else
    if idx < 24 then
      if idx < 20 then
        if idx < 18 then
          if idx < 17 then
            back1_16
          else
            back1_17
        else
          if idx < 19 then
            back1_18
          else
            back1_19
      else
        if idx < 22 then
          if idx < 21 then
            back1_20
          else
            back1_21
        else
          if idx < 23 then
            back1_22
          else
            back1_23
    else
      if idx < 28 then
        if idx < 26 then
          if idx < 25 then
            back1_24
          else
            back1_25
        else
          if idx < 27 then
            back1_26
          else
            back1_27
      else
        if idx < 30 then
          if idx < 29 then
            back1_28
          else
            back1_29
        else
          if idx < 31 then
            back1_30
          else
            back1_31


/-- Choices for an initial call, indexed by parity and initial column mask. -/
def choices (p : Bool) (idx : ℕ) : List (Letter × Word × ℕ) :=
  if p then out1 idx else out0 idx

def edges (p : Bool) : List (ℕ × Letter × Word × ℕ) :=
  (List.range 32).flatMap fun i => (choices p i).map (fun row => (i,row))

private def rows (p : Bool) (m : Mask) (f : Bool) : List (Letter × Word × ℕ) :=
  if f then choices p (maskId m) else if p then back1 (maskId m) else back0 (maskId m)

private def check (m : Mask) (x y : Port) (f : Bool) : Bool :=
  if index y = index x + (if dy m x f then 1 else -1) then
    let p := oddPort x
    let n := toggle m x y
    if dep m x y f then
      (rows p n false).all fun t =>
        decide (((x,t.1.2), (y,t.1.1) :: t.2.1, t.2.2) ∈ rows p m f)
    else
      decide (((x,y), [], maskId n) ∈ rows p m f)
  else true

private def ports : List Port := [a,b,c,d,e]

private lemma port_mem (x : Port) : x ∈ ports := by cases x <;> decide

private def verify (f : Bool) : Bool :=
  (List.range 32).all fun i =>
    ports.all fun x => ports.all fun y => check (maskOfId i) x y f

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private lemma verified (f : Bool) : verify f = true := by
  cases f <;> decide +kernel

private lemma local_check (m : Mask) (x y : Port) (f : Bool) : check m x y f = true := by
  have h := List.all_eq_true.mp (verified f) (maskId m) (List.mem_range.mpr (maskId_lt m))
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h x (port_mem x)) y (port_mem y)
  simpa only [maskOfId_maskId] using h'

private lemma single_rows {p m x f z n u} (h : Single p m x f z n u) :
    ((x,z), u, maskId n) ∈ rows p m f := by
  induction h with
  | @ret m x f z hx _ ha hd =>
    have h := local_check m x z f
    unfold adjacent at ha
    simp only [check, if_pos ha, hd, Bool.false_eq_true, if_false, hx, decide_eq_true_eq] at h
    exact h
  | @advance m x f y u z n v hx _ _ ha hd _ ih =>
    have h := local_check m x y f
    unfold adjacent at ha
    simp only [check, if_pos ha, hd, if_true, hx] at h
    exact of_decide_eq_true (List.all_eq_true.mp h _ ih)

theorem Single_choice {p m x z n u} (h : Single p m x true z n u) :
    ((x,z), u, maskId n) ∈ choices p (maskId m) :=
  single_rows h

theorem Single_edge {p m x z n u} (h : Single p m x true z n u) :
    (maskId m, (x,z), u, maskId n) ∈ edges p :=
  List.mem_flatMap.mpr ⟨maskId m, List.mem_range.mpr (maskId_lt m),
    List.mem_map.mpr ⟨_, Single_choice h, rfl⟩⟩

end Langton.BoardUpper.Sharp
