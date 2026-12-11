import Langton.DiagonalTable

/-! A rational certificate. All rows are checked by kernel reduction. -/
namespace Langton.Diagonal

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
private def rows (i : ℕ) : Row :=
  bif i.ble 50 then
    bif i.ble 24 then
      bif i.ble 11 then
        bif i.ble 5 then
          bif i.ble 2 then
            bif i.ble 0 then
              ⟨[false],92993,4,8⟩
            else
              bif i.ble 1 then
                ⟨[true],44572,6,10⟩
              else
                ⟨[false,false],17385,12,20⟩
          else
            bif i.ble 3 then
              ⟨[false,true],92993,14,22⟩
            else
              bif i.ble 4 then
                ⟨[true,false],44572,16,24⟩
              else
                ⟨[true,true],44572,18,26⟩
        else
          bif i.ble 8 then
            bif i.ble 6 then
              ⟨[false,false,false],-30285,28,40⟩
            else
              bif i.ble 7 then
                ⟨[false,false,true],17385,12,42⟩
              else
                ⟨[false,true,false],92993,30,22⟩
          else
            bif i.ble 9 then
              ⟨[false,true,true],84687,32,22⟩
            else
              bif i.ble 10 then
                ⟨[true,false,false],44572,34,44⟩
              else
                ⟨[true,false,true],44572,16,46⟩
      else
        bif i.ble 17 then
          bif i.ble 14 then
            bif i.ble 12 then
              ⟨[true,true,false],44572,36,26⟩
            else
              bif i.ble 13 then
                ⟨[true,true,true],44572,38,26⟩
              else
                ⟨[false,false,false,false],-79393,28,62⟩
          else
            bif i.ble 15 then
              ⟨[false,false,true,false],17385,12,64⟩
            else
              bif i.ble 16 then
                ⟨[false,false,true,true],12722,48,66⟩
              else
                ⟨[false,true,false,false],109542,50,22⟩
        else
          bif i.ble 20 then
            bif i.ble 18 then
              ⟨[false,true,true,false],29293,52,68⟩
            else
              bif i.ble 19 then
                ⟨[false,true,true,true],84687,54,22⟩
              else
                ⟨[true,false,false,false],17810,56,70⟩
          else
            bif i.ble 22 then
              bif i.ble 21 then
                ⟨[true,false,false,true],44572,34,72⟩
              else
                ⟨[true,true,false,false],44572,58,74⟩
            else
              bif i.ble 23 then
                ⟨[true,true,false,true],44572,60,26⟩
              else
                ⟨[false,false,false,true,true],-48878,28,84⟩
    else
      bif i.ble 37 then
        bif i.ble 30 then
          bif i.ble 27 then
            bif i.ble 25 then
              ⟨[false,false,true,false,false],26675,76,86⟩
            else
              bif i.ble 26 then
                ⟨[false,false,true,true,false],-25038,48,13⟩
              else
                ⟨[false,false,true,true,true],12722,13,66⟩
          else
            bif i.ble 28 then
              ⟨[false,true,false,false,false],38638,78,22⟩
            else
              bif i.ble 29 then
                ⟨[false,true,true,false,false],29293,13,68⟩
              else
                ⟨[false,true,true,false,true],17427,52,13⟩
        else
          bif i.ble 33 then
            bif i.ble 31 then
              ⟨[true,false,false,false,false],-9760,80,88⟩
            else
              bif i.ble 32 then
                ⟨[true,false,false,true,false],44572,13,72⟩
              else
                ⟨[true,false,false,true,true],41954,34,13⟩
          else
            bif i.ble 35 then
              bif i.ble 34 then
                ⟨[true,false,true,true,false],51257,16,90⟩
              else
                ⟨[true,true,false,false,false],-3098,58,13⟩
            else
              bif i.ble 36 then
                ⟨[true,true,false,false,true],44572,13,74⟩
              else
                ⟨[true,true,true,false,false],44572,82,26⟩
      else
        bif i.ble 43 then
          bif i.ble 40 then
            bif i.ble 38 then
              ⟨[false,false,false,true,false,false],-19846,28,102⟩
            else
              bif i.ble 39 then
                ⟨[false,false,true,false,false,false],-13130,92,104⟩
              else
                ⟨[false,true,false,false,false,false],17427,94,22⟩
          else
            bif i.ble 41 then
              ⟨[false,true,true,true,false,false],17385,96,22⟩
            else
              bif i.ble 42 then
                ⟨[true,false,false,false,true,true],7371,56,106⟩
              else
                ⟨[true,false,false,true,false,false],49787,13,108⟩
        else
          bif i.ble 46 then
            bif i.ble 44 then
              ⟨[true,true,false,false,false,false],-52207,98,13⟩
            else
              bif i.ble 45 then
                ⟨[true,true,false,true,true,false],56480,100,26⟩
              else
                ⟨[false,false,false,true,false,false,false],-48878,28,114⟩
          else
            bif i.ble 48 then
              bif i.ble 47 then
                ⟨[false,false,true,false,false,false,false],-25038,92,116⟩
              else
                ⟨[false,false,true,true,true,false,false],-79435,13,118⟩
            else
              bif i.ble 49 then
                ⟨[false,true,true,false,false,false,false],-58182,13,120⟩
              else
                ⟨[false,true,true,false,true,true,false],-79393,110,13⟩
  else
    bif i.ble 75 then
      bif i.ble 62 then
        bif i.ble 56 then
          bif i.ble 53 then
            bif i.ble 51 then
              ⟨[true,false,false,false,true,false,false],23670,56,122⟩
            else
              bif i.ble 52 then
                ⟨[true,false,false,true,false,false,false],27440,13,124⟩
              else
                ⟨[true,true,false,false,false,true,true],-21692,112,13⟩
          else
            bif i.ble 54 then
              ⟨[true,true,false,false,true,false,false],53862,13,126⟩
            else
              bif i.ble 55 then
                ⟨[false,false,true,true,false,true,true,false],-79393,128,13⟩
              else
                ⟨[false,true,true,false,false,false,true,true],-3827,13,138⟩
        else
          bif i.ble 59 then
            bif i.ble 57 then
              ⟨[true,false,false,false,true,false,false,false],7371,56,140⟩
            else
              bif i.ble 58 then
                ⟨[true,false,false,true,false,false,false,false],20755,13,142⟩
              else
                ⟨[true,false,false,true,true,true,false,false],-9783,130,13⟩
          else
            bif i.ble 60 then
              ⟨[true,false,true,true,false,false,false,false],2148,132,144⟩
            else
              bif i.ble 61 then
                ⟨[true,true,false,false,false,true,false,false],7341,134,13⟩
              else
                ⟨[true,true,false,false,true,false,false,false],14057,13,146⟩
      else
        bif i.ble 68 then
          bif i.ble 65 then
            bif i.ble 63 then
              ⟨[true,true,true,false,false,true,false,false],44572,136,26⟩
            else
              bif i.ble 64 then
                ⟨[false,false,false,true,true,false,true,true,false],-79393,28,21⟩
              else
                ⟨[false,true,false,false,true,true,true,false,false],17385,21,22⟩
          else
            bif i.ble 66 then
              ⟨[false,true,false,true,true,false,false,false,false],38638,148,22⟩
            else
              bif i.ble 67 then
                ⟨[false,true,true,false,false,false,true,false,false],47887,13,152⟩
              else
                ⟨[false,true,true,true,false,false,true,false,false],17385,21,22⟩
        else
          bif i.ble 71 then
            bif i.ble 69 then
              ⟨[true,false,true,true,false,false,false,true,true],32663,16,21⟩
            else
              bif i.ble 70 then
                ⟨[true,true,false,false,false,true,false,false,false],-21692,150,13⟩
              else
                ⟨[true,true,false,false,true,false,false,false,false],2148,13,154⟩
          else
            bif i.ble 73 then
              bif i.ble 72 then
                ⟨[true,true,false,true,true,false,false,false,false],-64115,100,21⟩
              else
                ⟨[true,true,true,false,false,true,false,false,false],-9783,136,21⟩
            else
              bif i.ble 74 then
                ⟨[false,false,true,false,true,true,false,false,false,false],-13130,156,160⟩
              else
                ⟨[false,true,true,false,false,false,true,false,false,false],-3827,13,162⟩
    else
      bif i.ble 88 then
        bif i.ble 81 then
          bif i.ble 78 then
            bif i.ble 76 then
              ⟨[true,false,true,true,false,false,false,true,false,false],61696,16,164⟩
            else
              bif i.ble 77 then
                ⟨[true,true,true,false,false,true,false,false,false,false],-30995,158,21⟩
              else
                ⟨[false,false,false,true,false,true,true,false,false,false,false],-42193,28,166⟩
          else
            bif i.ble 79 then
              ⟨[false,true,true,true,false,false,true,false,false,false,false],-20398,21,168⟩
            else
              bif i.ble 80 then
                ⟨[true,false,false,true,false,true,true,false,false,false,false],27440,13,170⟩
              else
                ⟨[true,false,true,true,false,false,false,true,false,false,false],32663,16,172⟩
        else
          bif i.ble 84 then
            bif i.ble 82 then
              ⟨[true,true,false,true,true,false,false,false,true,false,false],75074,100,174⟩
            else
              bif i.ble 83 then
                ⟨[true,false,false,false,true,false,true,true,false,false,false,false],11124,56,180⟩
              else
                ⟨[true,false,true,true,true,false,false,true,false,false,false,false],23360,176,182⟩
          else
            bif i.ble 86 then
              bif i.ble 85 then
                ⟨[true,true,false,false,true,false,true,true,false,false,false,false],14057,13,184⟩
              else
                ⟨[true,true,false,true,true,false,false,false,true,false,false,false],23360,100,186⟩
            else
              bif i.ble 87 then
                ⟨[true,true,true,false,true,true,false,false,false,true,false,false],98904,178,26⟩
              else
                ⟨[false,true,false,true,true,true,false,false,true,false,false,false,false],76422,188,22⟩
      else
        bif i.ble 94 then
          bif i.ble 91 then
            bif i.ble 89 then
              ⟨[false,true,true,true,false,true,true,false,false,false,true,false,false],17385,29,22⟩
            else
              bif i.ble 90 then
                ⟨[true,true,false,false,false,true,false,true,true,false,false,false,false],-15006,190,13⟩
              else
                ⟨[true,true,false,true,true,true,false,false,true,false,false,false,false],-9760,60,29⟩
          else
            bif i.ble 92 then
              ⟨[true,true,true,false,false,true,false,true,true,false,false,false,false],-9783,82,29⟩
            else
              bif i.ble 93 then
                ⟨[true,true,true,false,true,true,false,false,false,true,false,false,false],-9783,178,29⟩
              else
                ⟨[false,false,true,false,true,true,true,false,false,true,false,false,false,false],8082,12,192⟩
        else
          bif i.ble 97 then
            bif i.ble 95 then
              ⟨[false,true,true,false,false,false,true,false,true,true,false,false,false,false],8082,13,194⟩
            else
              bif i.ble 96 then
                ⟨[true,false,false,true,false,true,true,true,false,false,true,false,false,false,false],39349,13,196⟩
              else
                ⟨[true,false,true,true,false,false,false,true,false,true,true,false,false,false,false],39349,16,198⟩
          else
            bif i.ble 99 then
              bif i.ble 98 then
                ⟨[true,true,false,false,true,false,true,true,true,false,false,true,false,false,false,false],14057,13,200⟩
              else
                ⟨[true,true,false,true,true,false,false,false,true,false,true,true,false,false,false,false],35268,100,202⟩
            else
              bif i.ble 100 then
                ⟨[true,true,true,false,false,true,false,true,true,true,false,false,true,false,false,false,false],-9783,82,37⟩
              else
                ⟨[true,true,true,false,true,true,false,false,false,true,false,true,true,false,false,false,false],28000,38,37⟩

def signTable : Table := ⟨57,32,34817,109542,102,rows⟩
private theorem block0 : signTable.block 0 32 = true := by decide +kernel
private theorem block32 : signTable.block 32 32 = true := by decide +kernel
private theorem block64 : signTable.block 64 32 = true := by decide +kernel
private theorem block96 : signTable.block 96 6 = true := by decide +kernel

theorem signTable_valid : signTable.Valid := by
  refine ⟨by decide +kernel, ?_⟩
  intro i hi
  change i < 102 at hi
  by_cases e0 : i < 32
  · exact signTable.block_sound block0 (by omega) e0
  by_cases e32 : i < 64
  · exact signTable.block_sound block32 (by omega) e32
  by_cases e64 : i < 96
  · exact signTable.block_sound block64 (by omega) e64
  by_cases e96 : i < 102
  · exact signTable.block_sound block96 (by omega) e96
  omega

end Langton.Diagonal
