import Langton.CriticalTable

/-! A two-rate certificate. All rows are checked by kernel reduction. -/
namespace Langton.Diagonal.Critical

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
private def rows (i : ℕ) : Entry :=
  bif i.ble 46 then
    bif i.ble 22 then
      bif i.ble 10 then
        bif i.ble 4 then
          bif i.ble 1 then
            bif i.ble 0 then
              ⟨[false],⟨34158048,0,-67⟩,4,8⟩
            else
              ⟨[true],⟨15905056,0,-52⟩,6,10⟩
          else
            bif i.ble 2 then
              ⟨[false,false],⟨6699968,0,24⟩,12,18⟩
            else
              bif i.ble 3 then
                ⟨[false,true],⟨34158048,0,-67⟩,4,20⟩
              else
                ⟨[true,false],⟨15905056,0,-52⟩,14,22⟩
        else
          bif i.ble 7 then
            bif i.ble 5 then
              ⟨[true,true],⟨15841200,0,-52⟩,16,24⟩
            else
              bif i.ble 6 then
                ⟨[false,false,false],⟨-11984052,0,16⟩,26,38⟩
              else
                ⟨[false,true,false],⟨0,18420000,-67⟩,28,20⟩
          else
            bif i.ble 8 then
              ⟨[false,true,true],⟨22603796,0,-67⟩,30,20⟩
            else
              bif i.ble 9 then
                ⟨[true,false,false],⟨15841200,0,27⟩,32,40⟩
              else
                ⟨[true,false,true],⟨-6140000,12280000,-52⟩,14,42⟩
      else
        bif i.ble 16 then
          bif i.ble 13 then
            bif i.ble 11 then
              ⟨[true,true,false],⟨15841200,0,-72⟩,34,24⟩
            else
              bif i.ble 12 then
                ⟨[true,true,true],⟨-6140000,12280000,-52⟩,36,24⟩
              else
                ⟨[false,false,false,false],⟨-6140000,-12280000,78⟩,26,58⟩
          else
            bif i.ble 14 then
              ⟨[false,false,true,false],⟨6140000,0,-18⟩,12,60⟩
            else
              bif i.ble 15 then
                ⟨[false,false,true,true],⟨211216,0,24⟩,44,62⟩
              else
                ⟨[false,true,false,false],⟨33799472,0,53⟩,46,20⟩
        else
          bif i.ble 19 then
            bif i.ble 17 then
              ⟨[false,true,true,false],⟨11188308,0,-96⟩,48,64⟩
            else
              bif i.ble 18 then
                ⟨[false,true,true,true],⟨22603796,0,-67⟩,50,20⟩
              else
                ⟨[true,false,false,false],⟨5349168,0,22⟩,52,66⟩
          else
            bif i.ble 20 then
              ⟨[true,true,false,false],⟨-6140000,12280000,-37⟩,54,68⟩
            else
              bif i.ble 21 then
                ⟨[true,true,false,true],⟨-6140000,12280000,-52⟩,56,24⟩
              else
                ⟨[false,false,false,true,true],⟨-15961544,0,16⟩,26,78⟩
    else
      bif i.ble 34 then
        bif i.ble 28 then
          bif i.ble 25 then
            bif i.ble 23 then
              ⟨[false,false,true,false,false],⟨6498576,0,103⟩,70,60⟩
            else
              bif i.ble 24 then
                ⟨[false,false,true,true,false],⟨-6197716,0,-79⟩,44,13⟩
              else
                ⟨[false,false,true,true,true],⟨211216,0,24⟩,13,62⟩
          else
            bif i.ble 26 then
              ⟨[false,true,false,false,false],⟨15297196,0,-96⟩,72,20⟩
            else
              bif i.ble 27 then
                ⟨[false,true,true,false,false],⟨6812944,0,-96⟩,13,64⟩
              else
                ⟨[false,true,true,false,true],⟨11188308,0,-220⟩,48,13⟩
        else
          bif i.ble 31 then
            bif i.ble 29 then
              ⟨[true,false,false,false,false],⟨18420000,-12280000,22⟩,74,80⟩
            else
              bif i.ble 30 then
                ⟨[true,false,false,true,false],⟨-6140000,12280000,-42⟩,13,40⟩
              else
                ⟨[true,false,false,true,true],⟨12197724,0,27⟩,32,13⟩
          else
            bif i.ble 32 then
              ⟨[true,false,true,true,false],⟨15905056,0,-52⟩,14,82⟩
            else
              bif i.ble 33 then
                ⟨[true,true,false,false,false],⟨-2957024,0,101⟩,54,13⟩
              else
                ⟨[true,true,true,false,false],⟨-6140000,12280000,-30⟩,76,24⟩
      else
        bif i.ble 40 then
          bif i.ble 37 then
            bif i.ble 35 then
              ⟨[false,false,false,true,false,false],⟨-8831776,0,137⟩,26,94⟩
            else
              bif i.ble 36 then
                ⟨[false,false,true,false,false,false],⟨-3891532,0,4⟩,84,96⟩
              else
                ⟨[false,true,false,false,false,false],⟨6140000,0,3⟩,86,20⟩
          else
            bif i.ble 38 then
              ⟨[false,true,true,true,false,false],⟨6140000,0,-33⟩,88,20⟩
            else
              bif i.ble 39 then
                ⟨[true,false,false,false,true,true],⟨3115436,0,22⟩,52,98⟩
              else
                ⟨[true,true,false,false,false,false],⟨-18420000,0,59⟩,90,13⟩
        else
          bif i.ble 43 then
            bif i.ble 41 then
              ⟨[true,true,false,true,true,false],⟨15841200,0,-10⟩,92,24⟩
            else
              bif i.ble 42 then
                ⟨[false,false,false,true,false,false,false],⟨92100000,-61400000,45⟩,26,104⟩
              else
                ⟨[false,false,true,false,false,false,false],⟨-30700000,12280000,28⟩,84,106⟩
          else
            bif i.ble 44 then
              ⟨[false,false,true,true,true,false,false],⟨-27089680,0,-125⟩,13,108⟩
            else
              bif i.ble 45 then
                ⟨[false,true,true,false,false,false,false],⟨12280000,-18420000,59⟩,13,110⟩
              else
                ⟨[false,true,true,false,true,true,false],⟨-25872732,0,-220⟩,100,13⟩
  else
    bif i.ble 70 then
      bif i.ble 58 then
        bif i.ble 52 then
          bif i.ble 49 then
            bif i.ble 47 then
              ⟨[true,false,false,false,true,false,false],⟨7118716,0,103⟩,52,112⟩
            else
              bif i.ble 48 then
                ⟨[true,false,false,true,false,false,false],⟨9892768,0,14⟩,13,114⟩
              else
                ⟨[true,true,false,false,false,true,true],⟨-7224324,0,101⟩,102,13⟩
          else
            bif i.ble 50 then
              ⟨[false,false,true,true,false,true,true,false],⟨-27009860,0,-79⟩,116,13⟩
            else
              bif i.ble 51 then
                ⟨[false,true,true,false,false,false,true,true],⟨-785920,0,-96⟩,13,124⟩
              else
                ⟨[true,false,false,false,true,false,false,false],⟨-325420000,184200000,0⟩,52,126⟩
        else
          bif i.ble 55 then
            bif i.ble 53 then
              ⟨[true,false,false,true,false,false,false,false],⟨7118716,0,31⟩,13,128⟩
            else
              bif i.ble 54 then
                ⟨[true,false,false,true,true,true,false,false],⟨-3133856,0,-72⟩,118,13⟩
              else
                ⟨[true,false,true,true,false,false,false,false],⟨-42980000,24560000,9⟩,120,130⟩
          else
            bif i.ble 56 then
              ⟨[true,true,false,false,false,true,false,false],⟨195252,0,222⟩,122,13⟩
            else
              bif i.ble 57 then
                ⟨[true,true,false,false,true,false,false,false],⟨5136724,0,90⟩,54,132⟩
              else
                ⟨[false,false,false,true,true,false,true,true,false],⟨-27649648,0,16⟩,26,21⟩
      else
        bif i.ble 64 then
          bif i.ble 61 then
            bif i.ble 59 then
              ⟨[false,true,false,false,true,true,true,false,false],⟨6498576,0,-96⟩,21,20⟩
            else
              bif i.ble 60 then
                ⟨[false,true,false,true,true,false,false,false,false],⟨24560000,-6140000,-16⟩,134,20⟩
              else
                ⟨[false,true,true,false,false,false,true,false,false],⟨12427360,0,345⟩,13,138⟩
          else
            bif i.ble 62 then
              ⟨[true,false,true,true,false,false,false,true,true],⟨11637756,0,-52⟩,14,21⟩
            else
              bif i.ble 63 then
                ⟨[true,true,false,false,false,true,false,false,false],⟨79820000,-49120000,26⟩,136,13⟩
              else
                ⟨[true,true,false,false,true,false,false,false,false],⟨195252,0,114⟩,54,140⟩
        else
          bif i.ble 67 then
            bif i.ble 65 then
              ⟨[true,true,false,true,true,false,false,false,false],⟨-11135504,0,-154⟩,92,21⟩
            else
              bif i.ble 66 then
                ⟨[true,true,true,false,false,true,false,false,false],⟨-3335248,0,-30⟩,76,21⟩
              else
                ⟨[false,false,true,false,true,true,false,false,false,false],⟨-92100000,49120000,15⟩,142,146⟩
          else
            bif i.ble 68 then
              ⟨[false,true,true,false,false,false,true,false,false,false],⟨-12280000,6140000,9⟩,13,148⟩
            else
              bif i.ble 69 then
                ⟨[true,false,true,true,false,false,false,true,false,false],⟨19057332,0,242⟩,14,150⟩
              else
                ⟨[true,true,true,false,false,true,false,false,false,false],⟨-12132640,0,239⟩,144,21⟩
    else
      bif i.ble 82 then
        bif i.ble 76 then
          bif i.ble 73 then
            bif i.ble 71 then
              ⟨[false,false,false,true,false,true,true,false,false,false,false],⟨-15079840,0,78⟩,26,152⟩
            else
              bif i.ble 72 then
                ⟨[false,true,true,true,false,false,true,false,false,false,false],⟨-9526824,0,370⟩,88,154⟩
              else
                ⟨[true,false,false,true,false,true,true,false,false,false,false],⟨337700000,-184200000,-20⟩,13,156⟩
          else
            bif i.ble 74 then
              ⟨[true,false,true,true,false,false,false,true,false,false,false],⟨55260000,-24560000,-24⟩,14,158⟩
            else
              bif i.ble 75 then
                ⟨[true,true,false,true,true,false,false,false,true,false,false],⟨21454388,0,431⟩,92,160⟩
              else
                ⟨[true,false,false,false,true,false,true,true,false,false,false,false],⟨3610320,0,64⟩,52,166⟩
        else
          bif i.ble 79 then
            bif i.ble 77 then
              ⟨[true,false,true,true,true,false,false,true,false,false,false,false],⟨6728212,0,258⟩,162,168⟩
            else
              bif i.ble 78 then
                ⟨[true,true,false,false,true,false,true,true,false,false,false,false],⟨-104380000,61400000,-4⟩,54,170⟩
              else
                ⟨[true,true,false,true,true,false,false,false,true,false,false,false],⟨8040944,0,31⟩,92,172⟩
          else
            bif i.ble 80 then
              ⟨[true,true,true,false,true,true,false,false,false,true,false,false],⟨25725372,0,714⟩,164,24⟩
            else
              bif i.ble 81 then
                ⟨[false,true,false,true,true,true,false,false,true,false,false,false,false],⟨24060204,0,399⟩,174,20⟩
              else
                ⟨[false,true,true,true,false,true,true,false,false,false,true,false,false],⟨6498576,0,-96⟩,29,20⟩
      else
        bif i.ble 88 then
          bif i.ble 85 then
            bif i.ble 83 then
              ⟨[true,true,false,false,false,true,false,true,true,false,false,false,false],⟨-6052812,0,164⟩,176,13⟩
            else
              bif i.ble 84 then
                ⟨[true,true,false,true,true,true,false,false,true,false,false,false,false],⟨-499796,0,455⟩,56,29⟩
              else
                ⟨[true,true,true,false,false,true,false,true,true,false,false,false,false],⟨18420000,-12280000,20⟩,76,29⟩
          else
            bif i.ble 86 then
              ⟨[true,true,true,false,true,true,false,false,false,true,false,false,false],⟨-3133856,0,-72⟩,164,29⟩
            else
              bif i.ble 87 then
                ⟨[false,false,true,false,true,true,true,false,false,true,false,false,false,false],⟨1030292,0,334⟩,12,178⟩
              else
                ⟨[false,true,true,false,false,false,true,false,true,true,false,false,false,false],⟨1300452,0,257⟩,13,180⟩
        else
          bif i.ble 91 then
            bif i.ble 89 then
              ⟨[true,false,false,true,false,true,true,true,false,false,true,false,false,false,false],⟨12656996,0,234⟩,13,182⟩
            else
              bif i.ble 90 then
                ⟨[true,false,true,true,false,false,false,true,false,true,true,false,false,false,false],⟨12809268,0,183⟩,14,184⟩
              else
                ⟨[true,true,false,false,true,false,true,true,true,false,false,true,false,false,false,false],⟨10057320,0,420⟩,54,186⟩
          else
            bif i.ble 92 then
              ⟨[true,true,false,true,true,false,false,false,true,false,true,true,false,false,false,false],⟨10327480,0,343⟩,92,188⟩
            else
              bif i.ble 93 then
                ⟨[true,true,true,false,false,true,false,true,true,true,false,false,true,false,false,false,false],⟨-3335248,0,-30⟩,76,37⟩
              else
                ⟨[true,true,true,false,true,true,false,false,false,true,false,true,true,false,false,false,false],⟨5910364,0,582⟩,36,37⟩

def criticalTable : Duo := ⟨95,rows⟩
private theorem block0 : criticalTable.block 0 32 = true := by decide +kernel
private theorem block32 : criticalTable.block 32 32 = true := by decide +kernel
private theorem block64 : criticalTable.block 64 31 = true := by decide +kernel

theorem criticalTable_valid : criticalTable.Valid := by
  refine ⟨by decide +kernel, ?_⟩
  intro i hi
  change i < 95 at hi
  by_cases e0 : i < 32
  · exact criticalTable.block_sound block0 (by omega) e0
  by_cases e32 : i < 64
  · exact criticalTable.block_sound block32 (by omega) e32
  by_cases e64 : i < 95
  · exact criticalTable.block_sound block64 (by omega) e64
  omega

end Langton.Diagonal.Critical
