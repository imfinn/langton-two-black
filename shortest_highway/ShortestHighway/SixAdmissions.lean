import ShortestHighway.RowShards
import ShortestHighway.OracleBounds

namespace Highway.Crossing
open Prefix.Rows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private abbrev ok (p : List Bool) := shard 6 8 512 p 0 none [] [] = true

private theorem branch0000000 : ok [false, false, false, false, false, false, false] := by decide +kernel
private theorem branch0000001 : ok [false, false, false, false, false, false, true] := by decide +kernel
private theorem branch0000010 : ok [false, false, false, false, false, true, false] := by decide +kernel
private theorem branch0000011 : ok [false, false, false, false, false, true, true] := by decide +kernel
private theorem branch0000100 : ok [false, false, false, false, true, false, false] := by decide +kernel
private theorem branch0000101 : ok [false, false, false, false, true, false, true] := by decide +kernel
private theorem branch0000110 : ok [false, false, false, false, true, true, false] := by decide +kernel
private theorem branch0000111 : ok [false, false, false, false, true, true, true] := by decide +kernel
private theorem branch0001000 : ok [false, false, false, true, false, false, false] := by decide +kernel
private theorem branch0001001 : ok [false, false, false, true, false, false, true] := by decide +kernel
private theorem branch0001010 : ok [false, false, false, true, false, true, false] := by decide +kernel
private theorem branch0001011 : ok [false, false, false, true, false, true, true] := by decide +kernel
private theorem branch0001100 : ok [false, false, false, true, true, false, false] := by decide +kernel
private theorem branch0001101 : ok [false, false, false, true, true, false, true] := by decide +kernel
private theorem branch0001110 : ok [false, false, false, true, true, true, false] := by decide +kernel
private theorem branch0001111 : ok [false, false, false, true, true, true, true] := by decide +kernel
private theorem branch0010000 : ok [false, false, true, false, false, false, false] := by decide +kernel
private theorem branch0010001 : ok [false, false, true, false, false, false, true] := by decide +kernel
private theorem branch0010010 : ok [false, false, true, false, false, true, false] := by decide +kernel
private theorem branch0010011 : ok [false, false, true, false, false, true, true] := by decide +kernel
private theorem branch0010100 : ok [false, false, true, false, true, false, false] := by decide +kernel
private theorem branch0010101 : ok [false, false, true, false, true, false, true] := by decide +kernel
private theorem branch0010110 : ok [false, false, true, false, true, true, false] := by decide +kernel
private theorem branch0010111 : ok [false, false, true, false, true, true, true] := by decide +kernel
private theorem branch0011000 : ok [false, false, true, true, false, false, false] := by decide +kernel
private theorem branch0011001 : ok [false, false, true, true, false, false, true] := by decide +kernel
private theorem branch0011010 : ok [false, false, true, true, false, true, false] := by decide +kernel
private theorem branch0011011 : ok [false, false, true, true, false, true, true] := by decide +kernel
private theorem branch0011100 : ok [false, false, true, true, true, false, false] := by decide +kernel
private theorem branch0011101 : ok [false, false, true, true, true, false, true] := by decide +kernel
private theorem branch0011110 : ok [false, false, true, true, true, true, false] := by decide +kernel
private theorem branch0011111 : ok [false, false, true, true, true, true, true] := by decide +kernel
private theorem branch0100000 : ok [false, true, false, false, false, false, false] := by decide +kernel
private theorem branch0100001 : ok [false, true, false, false, false, false, true] := by decide +kernel
private theorem branch0100010 : ok [false, true, false, false, false, true, false] := by decide +kernel
private theorem branch0100011 : ok [false, true, false, false, false, true, true] := by decide +kernel
private theorem branch0100100 : ok [false, true, false, false, true, false, false] := by decide +kernel
private theorem branch0100101 : ok [false, true, false, false, true, false, true] := by decide +kernel
private theorem branch0100110 : ok [false, true, false, false, true, true, false] := by decide +kernel
private theorem branch0100111 : ok [false, true, false, false, true, true, true] := by decide +kernel
private theorem branch0101000 : ok [false, true, false, true, false, false, false] := by decide +kernel
private theorem branch0101001 : ok [false, true, false, true, false, false, true] := by decide +kernel
private theorem branch0101010 : ok [false, true, false, true, false, true, false] := by decide +kernel
private theorem branch0101011 : ok [false, true, false, true, false, true, true] := by decide +kernel
private theorem branch0101100 : ok [false, true, false, true, true, false, false] := by decide +kernel
private theorem branch0101101 : ok [false, true, false, true, true, false, true] := by decide +kernel
private theorem branch0101110 : ok [false, true, false, true, true, true, false] := by decide +kernel
private theorem branch0101111 : ok [false, true, false, true, true, true, true] := by decide +kernel
private theorem branch0110000 : ok [false, true, true, false, false, false, false] := by decide +kernel
private theorem branch0110001 : ok [false, true, true, false, false, false, true] := by decide +kernel
private theorem branch0110010 : ok [false, true, true, false, false, true, false] := by decide +kernel
private theorem branch0110011 : ok [false, true, true, false, false, true, true] := by decide +kernel
private theorem branch0110100 : ok [false, true, true, false, true, false, false] := by decide +kernel
private theorem branch0110101 : ok [false, true, true, false, true, false, true] := by decide +kernel
private theorem branch0110110 : ok [false, true, true, false, true, true, false] := by decide +kernel
private theorem branch0110111 : ok [false, true, true, false, true, true, true] := by decide +kernel
private theorem branch0111000 : ok [false, true, true, true, false, false, false] := by decide +kernel
private theorem branch0111001 : ok [false, true, true, true, false, false, true] := by decide +kernel
private theorem branch0111010 : ok [false, true, true, true, false, true, false] := by decide +kernel
private theorem branch0111011 : ok [false, true, true, true, false, true, true] := by decide +kernel
private theorem branch0111100 : ok [false, true, true, true, true, false, false] := by decide +kernel
private theorem branch0111101 : ok [false, true, true, true, true, false, true] := by decide +kernel
private theorem branch0111110 : ok [false, true, true, true, true, true, false] := by decide +kernel
private theorem branch0111111 : ok [false, true, true, true, true, true, true] := by decide +kernel
private theorem branch1000000 : ok [true, false, false, false, false, false, false] := by decide +kernel
private theorem branch1000001 : ok [true, false, false, false, false, false, true] := by decide +kernel
private theorem branch1000010 : ok [true, false, false, false, false, true, false] := by decide +kernel
private theorem branch1000011 : ok [true, false, false, false, false, true, true] := by decide +kernel
private theorem branch1000100 : ok [true, false, false, false, true, false, false] := by decide +kernel
private theorem branch1000101 : ok [true, false, false, false, true, false, true] := by decide +kernel
private theorem branch1000110 : ok [true, false, false, false, true, true, false] := by decide +kernel
private theorem branch1000111 : ok [true, false, false, false, true, true, true] := by decide +kernel
private theorem branch1001000 : ok [true, false, false, true, false, false, false] := by decide +kernel
private theorem branch1001001 : ok [true, false, false, true, false, false, true] := by decide +kernel
private theorem branch1001010 : ok [true, false, false, true, false, true, false] := by decide +kernel
private theorem branch1001011 : ok [true, false, false, true, false, true, true] := by decide +kernel
private theorem branch1001100 : ok [true, false, false, true, true, false, false] := by decide +kernel
private theorem branch1001101 : ok [true, false, false, true, true, false, true] := by decide +kernel
private theorem branch1001110 : ok [true, false, false, true, true, true, false] := by decide +kernel
private theorem branch1001111 : ok [true, false, false, true, true, true, true] := by decide +kernel
private theorem branch1010000 : ok [true, false, true, false, false, false, false] := by decide +kernel
private theorem branch1010001 : ok [true, false, true, false, false, false, true] := by decide +kernel
private theorem branch1010010 : ok [true, false, true, false, false, true, false] := by decide +kernel
private theorem branch1010011 : ok [true, false, true, false, false, true, true] := by decide +kernel
private theorem branch1010100 : ok [true, false, true, false, true, false, false] := by decide +kernel
private theorem branch1010101 : ok [true, false, true, false, true, false, true] := by decide +kernel
private theorem branch1010110 : ok [true, false, true, false, true, true, false] := by decide +kernel
private theorem branch1010111 : ok [true, false, true, false, true, true, true] := by decide +kernel
private theorem branch1011000 : ok [true, false, true, true, false, false, false] := by decide +kernel
private theorem branch1011001 : ok [true, false, true, true, false, false, true] := by decide +kernel
private theorem branch1011010 : ok [true, false, true, true, false, true, false] := by decide +kernel
private theorem branch1011011 : ok [true, false, true, true, false, true, true] := by decide +kernel
private theorem branch1011100 : ok [true, false, true, true, true, false, false] := by decide +kernel
private theorem branch1011101 : ok [true, false, true, true, true, false, true] := by decide +kernel
private theorem branch1011110 : ok [true, false, true, true, true, true, false] := by decide +kernel
private theorem branch1011111 : ok [true, false, true, true, true, true, true] := by decide +kernel
private theorem branch1100000 : ok [true, true, false, false, false, false, false] := by decide +kernel
private theorem branch1100001 : ok [true, true, false, false, false, false, true] := by decide +kernel
private theorem branch1100010 : ok [true, true, false, false, false, true, false] := by decide +kernel
private theorem branch1100011 : ok [true, true, false, false, false, true, true] := by decide +kernel
private theorem branch1100100 : ok [true, true, false, false, true, false, false] := by decide +kernel
private theorem branch1100101 : ok [true, true, false, false, true, false, true] := by decide +kernel
private theorem branch1100110 : ok [true, true, false, false, true, true, false] := by decide +kernel
private theorem branch1100111 : ok [true, true, false, false, true, true, true] := by decide +kernel
private theorem branch1101000 : ok [true, true, false, true, false, false, false] := by decide +kernel
private theorem branch1101001 : ok [true, true, false, true, false, false, true] := by decide +kernel
private theorem branch1101010 : ok [true, true, false, true, false, true, false] := by decide +kernel
private theorem branch1101011 : ok [true, true, false, true, false, true, true] := by decide +kernel
private theorem branch1101100 : ok [true, true, false, true, true, false, false] := by decide +kernel
private theorem branch1101101 : ok [true, true, false, true, true, false, true] := by decide +kernel
private theorem branch1101110 : ok [true, true, false, true, true, true, false] := by decide +kernel
private theorem branch1101111 : ok [true, true, false, true, true, true, true] := by decide +kernel
private theorem branch1110000 : ok [true, true, true, false, false, false, false] := by decide +kernel
private theorem branch1110001 : ok [true, true, true, false, false, false, true] := by decide +kernel
private theorem branch1110010 : ok [true, true, true, false, false, true, false] := by decide +kernel
private theorem branch1110011 : ok [true, true, true, false, false, true, true] := by decide +kernel
private theorem branch1110100 : ok [true, true, true, false, true, false, false] := by decide +kernel
private theorem branch1110101 : ok [true, true, true, false, true, false, true] := by decide +kernel
private theorem branch1110110 : ok [true, true, true, false, true, true, false] := by decide +kernel
private theorem branch1110111 : ok [true, true, true, false, true, true, true] := by decide +kernel
private theorem branch1111000 : ok [true, true, true, true, false, false, false] := by decide +kernel
private theorem branch1111001 : ok [true, true, true, true, false, false, true] := by decide +kernel
private theorem branch1111010 : ok [true, true, true, true, false, true, false] := by decide +kernel
private theorem branch1111011 : ok [true, true, true, true, false, true, true] := by decide +kernel
private theorem branch1111100 : ok [true, true, true, true, true, false, false] := by decide +kernel
private theorem branch1111101 : ok [true, true, true, true, true, false, true] := by decide +kernel
private theorem branch1111110 : ok [true, true, true, true, true, true, false] := by decide +kernel
private theorem branch1111111 : ok [true, true, true, true, true, true, true] := by decide +kernel
private theorem branch000000 : ok [false, false, false, false, false, false] := shard_pair (path := [false, false, false, false, false, false]) branch0000001 branch0000000
private theorem branch000001 : ok [false, false, false, false, false, true] := shard_pair (path := [false, false, false, false, false, true]) branch0000011 branch0000010
private theorem branch000010 : ok [false, false, false, false, true, false] := shard_pair (path := [false, false, false, false, true, false]) branch0000101 branch0000100
private theorem branch000011 : ok [false, false, false, false, true, true] := shard_pair (path := [false, false, false, false, true, true]) branch0000111 branch0000110
private theorem branch000100 : ok [false, false, false, true, false, false] := shard_pair (path := [false, false, false, true, false, false]) branch0001001 branch0001000
private theorem branch000101 : ok [false, false, false, true, false, true] := shard_pair (path := [false, false, false, true, false, true]) branch0001011 branch0001010
private theorem branch000110 : ok [false, false, false, true, true, false] := shard_pair (path := [false, false, false, true, true, false]) branch0001101 branch0001100
private theorem branch000111 : ok [false, false, false, true, true, true] := shard_pair (path := [false, false, false, true, true, true]) branch0001111 branch0001110
private theorem branch001000 : ok [false, false, true, false, false, false] := shard_pair (path := [false, false, true, false, false, false]) branch0010001 branch0010000
private theorem branch001001 : ok [false, false, true, false, false, true] := shard_pair (path := [false, false, true, false, false, true]) branch0010011 branch0010010
private theorem branch001010 : ok [false, false, true, false, true, false] := shard_pair (path := [false, false, true, false, true, false]) branch0010101 branch0010100
private theorem branch001011 : ok [false, false, true, false, true, true] := shard_pair (path := [false, false, true, false, true, true]) branch0010111 branch0010110
private theorem branch001100 : ok [false, false, true, true, false, false] := shard_pair (path := [false, false, true, true, false, false]) branch0011001 branch0011000
private theorem branch001101 : ok [false, false, true, true, false, true] := shard_pair (path := [false, false, true, true, false, true]) branch0011011 branch0011010
private theorem branch001110 : ok [false, false, true, true, true, false] := shard_pair (path := [false, false, true, true, true, false]) branch0011101 branch0011100
private theorem branch001111 : ok [false, false, true, true, true, true] := shard_pair (path := [false, false, true, true, true, true]) branch0011111 branch0011110
private theorem branch010000 : ok [false, true, false, false, false, false] := shard_pair (path := [false, true, false, false, false, false]) branch0100001 branch0100000
private theorem branch010001 : ok [false, true, false, false, false, true] := shard_pair (path := [false, true, false, false, false, true]) branch0100011 branch0100010
private theorem branch010010 : ok [false, true, false, false, true, false] := shard_pair (path := [false, true, false, false, true, false]) branch0100101 branch0100100
private theorem branch010011 : ok [false, true, false, false, true, true] := shard_pair (path := [false, true, false, false, true, true]) branch0100111 branch0100110
private theorem branch010100 : ok [false, true, false, true, false, false] := shard_pair (path := [false, true, false, true, false, false]) branch0101001 branch0101000
private theorem branch010101 : ok [false, true, false, true, false, true] := shard_pair (path := [false, true, false, true, false, true]) branch0101011 branch0101010
private theorem branch010110 : ok [false, true, false, true, true, false] := shard_pair (path := [false, true, false, true, true, false]) branch0101101 branch0101100
private theorem branch010111 : ok [false, true, false, true, true, true] := shard_pair (path := [false, true, false, true, true, true]) branch0101111 branch0101110
private theorem branch011000 : ok [false, true, true, false, false, false] := shard_pair (path := [false, true, true, false, false, false]) branch0110001 branch0110000
private theorem branch011001 : ok [false, true, true, false, false, true] := shard_pair (path := [false, true, true, false, false, true]) branch0110011 branch0110010
private theorem branch011010 : ok [false, true, true, false, true, false] := shard_pair (path := [false, true, true, false, true, false]) branch0110101 branch0110100
private theorem branch011011 : ok [false, true, true, false, true, true] := shard_pair (path := [false, true, true, false, true, true]) branch0110111 branch0110110
private theorem branch011100 : ok [false, true, true, true, false, false] := shard_pair (path := [false, true, true, true, false, false]) branch0111001 branch0111000
private theorem branch011101 : ok [false, true, true, true, false, true] := shard_pair (path := [false, true, true, true, false, true]) branch0111011 branch0111010
private theorem branch011110 : ok [false, true, true, true, true, false] := shard_pair (path := [false, true, true, true, true, false]) branch0111101 branch0111100
private theorem branch011111 : ok [false, true, true, true, true, true] := shard_pair (path := [false, true, true, true, true, true]) branch0111111 branch0111110
private theorem branch100000 : ok [true, false, false, false, false, false] := shard_pair (path := [true, false, false, false, false, false]) branch1000001 branch1000000
private theorem branch100001 : ok [true, false, false, false, false, true] := shard_pair (path := [true, false, false, false, false, true]) branch1000011 branch1000010
private theorem branch100010 : ok [true, false, false, false, true, false] := shard_pair (path := [true, false, false, false, true, false]) branch1000101 branch1000100
private theorem branch100011 : ok [true, false, false, false, true, true] := shard_pair (path := [true, false, false, false, true, true]) branch1000111 branch1000110
private theorem branch100100 : ok [true, false, false, true, false, false] := shard_pair (path := [true, false, false, true, false, false]) branch1001001 branch1001000
private theorem branch100101 : ok [true, false, false, true, false, true] := shard_pair (path := [true, false, false, true, false, true]) branch1001011 branch1001010
private theorem branch100110 : ok [true, false, false, true, true, false] := shard_pair (path := [true, false, false, true, true, false]) branch1001101 branch1001100
private theorem branch100111 : ok [true, false, false, true, true, true] := shard_pair (path := [true, false, false, true, true, true]) branch1001111 branch1001110
private theorem branch101000 : ok [true, false, true, false, false, false] := shard_pair (path := [true, false, true, false, false, false]) branch1010001 branch1010000
private theorem branch101001 : ok [true, false, true, false, false, true] := shard_pair (path := [true, false, true, false, false, true]) branch1010011 branch1010010
private theorem branch101010 : ok [true, false, true, false, true, false] := shard_pair (path := [true, false, true, false, true, false]) branch1010101 branch1010100
private theorem branch101011 : ok [true, false, true, false, true, true] := shard_pair (path := [true, false, true, false, true, true]) branch1010111 branch1010110
private theorem branch101100 : ok [true, false, true, true, false, false] := shard_pair (path := [true, false, true, true, false, false]) branch1011001 branch1011000
private theorem branch101101 : ok [true, false, true, true, false, true] := shard_pair (path := [true, false, true, true, false, true]) branch1011011 branch1011010
private theorem branch101110 : ok [true, false, true, true, true, false] := shard_pair (path := [true, false, true, true, true, false]) branch1011101 branch1011100
private theorem branch101111 : ok [true, false, true, true, true, true] := shard_pair (path := [true, false, true, true, true, true]) branch1011111 branch1011110
private theorem branch110000 : ok [true, true, false, false, false, false] := shard_pair (path := [true, true, false, false, false, false]) branch1100001 branch1100000
private theorem branch110001 : ok [true, true, false, false, false, true] := shard_pair (path := [true, true, false, false, false, true]) branch1100011 branch1100010
private theorem branch110010 : ok [true, true, false, false, true, false] := shard_pair (path := [true, true, false, false, true, false]) branch1100101 branch1100100
private theorem branch110011 : ok [true, true, false, false, true, true] := shard_pair (path := [true, true, false, false, true, true]) branch1100111 branch1100110
private theorem branch110100 : ok [true, true, false, true, false, false] := shard_pair (path := [true, true, false, true, false, false]) branch1101001 branch1101000
private theorem branch110101 : ok [true, true, false, true, false, true] := shard_pair (path := [true, true, false, true, false, true]) branch1101011 branch1101010
private theorem branch110110 : ok [true, true, false, true, true, false] := shard_pair (path := [true, true, false, true, true, false]) branch1101101 branch1101100
private theorem branch110111 : ok [true, true, false, true, true, true] := shard_pair (path := [true, true, false, true, true, true]) branch1101111 branch1101110
private theorem branch111000 : ok [true, true, true, false, false, false] := shard_pair (path := [true, true, true, false, false, false]) branch1110001 branch1110000
private theorem branch111001 : ok [true, true, true, false, false, true] := shard_pair (path := [true, true, true, false, false, true]) branch1110011 branch1110010
private theorem branch111010 : ok [true, true, true, false, true, false] := shard_pair (path := [true, true, true, false, true, false]) branch1110101 branch1110100
private theorem branch111011 : ok [true, true, true, false, true, true] := shard_pair (path := [true, true, true, false, true, true]) branch1110111 branch1110110
private theorem branch111100 : ok [true, true, true, true, false, false] := shard_pair (path := [true, true, true, true, false, false]) branch1111001 branch1111000
private theorem branch111101 : ok [true, true, true, true, false, true] := shard_pair (path := [true, true, true, true, false, true]) branch1111011 branch1111010
private theorem branch111110 : ok [true, true, true, true, true, false] := shard_pair (path := [true, true, true, true, true, false]) branch1111101 branch1111100
private theorem branch111111 : ok [true, true, true, true, true, true] := shard_pair (path := [true, true, true, true, true, true]) branch1111111 branch1111110
private theorem branch00000 : ok [false, false, false, false, false] := shard_pair (path := [false, false, false, false, false]) branch000001 branch000000
private theorem branch00001 : ok [false, false, false, false, true] := shard_pair (path := [false, false, false, false, true]) branch000011 branch000010
private theorem branch00010 : ok [false, false, false, true, false] := shard_pair (path := [false, false, false, true, false]) branch000101 branch000100
private theorem branch00011 : ok [false, false, false, true, true] := shard_pair (path := [false, false, false, true, true]) branch000111 branch000110
private theorem branch00100 : ok [false, false, true, false, false] := shard_pair (path := [false, false, true, false, false]) branch001001 branch001000
private theorem branch00101 : ok [false, false, true, false, true] := shard_pair (path := [false, false, true, false, true]) branch001011 branch001010
private theorem branch00110 : ok [false, false, true, true, false] := shard_pair (path := [false, false, true, true, false]) branch001101 branch001100
private theorem branch00111 : ok [false, false, true, true, true] := shard_pair (path := [false, false, true, true, true]) branch001111 branch001110
private theorem branch01000 : ok [false, true, false, false, false] := shard_pair (path := [false, true, false, false, false]) branch010001 branch010000
private theorem branch01001 : ok [false, true, false, false, true] := shard_pair (path := [false, true, false, false, true]) branch010011 branch010010
private theorem branch01010 : ok [false, true, false, true, false] := shard_pair (path := [false, true, false, true, false]) branch010101 branch010100
private theorem branch01011 : ok [false, true, false, true, true] := shard_pair (path := [false, true, false, true, true]) branch010111 branch010110
private theorem branch01100 : ok [false, true, true, false, false] := shard_pair (path := [false, true, true, false, false]) branch011001 branch011000
private theorem branch01101 : ok [false, true, true, false, true] := shard_pair (path := [false, true, true, false, true]) branch011011 branch011010
private theorem branch01110 : ok [false, true, true, true, false] := shard_pair (path := [false, true, true, true, false]) branch011101 branch011100
private theorem branch01111 : ok [false, true, true, true, true] := shard_pair (path := [false, true, true, true, true]) branch011111 branch011110
private theorem branch10000 : ok [true, false, false, false, false] := shard_pair (path := [true, false, false, false, false]) branch100001 branch100000
private theorem branch10001 : ok [true, false, false, false, true] := shard_pair (path := [true, false, false, false, true]) branch100011 branch100010
private theorem branch10010 : ok [true, false, false, true, false] := shard_pair (path := [true, false, false, true, false]) branch100101 branch100100
private theorem branch10011 : ok [true, false, false, true, true] := shard_pair (path := [true, false, false, true, true]) branch100111 branch100110
private theorem branch10100 : ok [true, false, true, false, false] := shard_pair (path := [true, false, true, false, false]) branch101001 branch101000
private theorem branch10101 : ok [true, false, true, false, true] := shard_pair (path := [true, false, true, false, true]) branch101011 branch101010
private theorem branch10110 : ok [true, false, true, true, false] := shard_pair (path := [true, false, true, true, false]) branch101101 branch101100
private theorem branch10111 : ok [true, false, true, true, true] := shard_pair (path := [true, false, true, true, true]) branch101111 branch101110
private theorem branch11000 : ok [true, true, false, false, false] := shard_pair (path := [true, true, false, false, false]) branch110001 branch110000
private theorem branch11001 : ok [true, true, false, false, true] := shard_pair (path := [true, true, false, false, true]) branch110011 branch110010
private theorem branch11010 : ok [true, true, false, true, false] := shard_pair (path := [true, true, false, true, false]) branch110101 branch110100
private theorem branch11011 : ok [true, true, false, true, true] := shard_pair (path := [true, true, false, true, true]) branch110111 branch110110
private theorem branch11100 : ok [true, true, true, false, false] := shard_pair (path := [true, true, true, false, false]) branch111001 branch111000
private theorem branch11101 : ok [true, true, true, false, true] := shard_pair (path := [true, true, true, false, true]) branch111011 branch111010
private theorem branch11110 : ok [true, true, true, true, false] := shard_pair (path := [true, true, true, true, false]) branch111101 branch111100
private theorem branch11111 : ok [true, true, true, true, true] := shard_pair (path := [true, true, true, true, true]) branch111111 branch111110
private theorem branch0000 : ok [false, false, false, false] := shard_pair (path := [false, false, false, false]) branch00001 branch00000
private theorem branch0001 : ok [false, false, false, true] := shard_pair (path := [false, false, false, true]) branch00011 branch00010
private theorem branch0010 : ok [false, false, true, false] := shard_pair (path := [false, false, true, false]) branch00101 branch00100
private theorem branch0011 : ok [false, false, true, true] := shard_pair (path := [false, false, true, true]) branch00111 branch00110
private theorem branch0100 : ok [false, true, false, false] := shard_pair (path := [false, true, false, false]) branch01001 branch01000
private theorem branch0101 : ok [false, true, false, true] := shard_pair (path := [false, true, false, true]) branch01011 branch01010
private theorem branch0110 : ok [false, true, true, false] := shard_pair (path := [false, true, true, false]) branch01101 branch01100
private theorem branch0111 : ok [false, true, true, true] := shard_pair (path := [false, true, true, true]) branch01111 branch01110
private theorem branch1000 : ok [true, false, false, false] := shard_pair (path := [true, false, false, false]) branch10001 branch10000
private theorem branch1001 : ok [true, false, false, true] := shard_pair (path := [true, false, false, true]) branch10011 branch10010
private theorem branch1010 : ok [true, false, true, false] := shard_pair (path := [true, false, true, false]) branch10101 branch10100
private theorem branch1011 : ok [true, false, true, true] := shard_pair (path := [true, false, true, true]) branch10111 branch10110
private theorem branch1100 : ok [true, true, false, false] := shard_pair (path := [true, true, false, false]) branch11001 branch11000
private theorem branch1101 : ok [true, true, false, true] := shard_pair (path := [true, true, false, true]) branch11011 branch11010
private theorem branch1110 : ok [true, true, true, false] := shard_pair (path := [true, true, true, false]) branch11101 branch11100
private theorem branch1111 : ok [true, true, true, true] := shard_pair (path := [true, true, true, true]) branch11111 branch11110
private theorem branch000 : ok [false, false, false] := shard_pair (path := [false, false, false]) branch0001 branch0000
private theorem branch001 : ok [false, false, true] := shard_pair (path := [false, false, true]) branch0011 branch0010
private theorem branch010 : ok [false, true, false] := shard_pair (path := [false, true, false]) branch0101 branch0100
private theorem branch011 : ok [false, true, true] := shard_pair (path := [false, true, true]) branch0111 branch0110
private theorem branch100 : ok [true, false, false] := shard_pair (path := [true, false, false]) branch1001 branch1000
private theorem branch101 : ok [true, false, true] := shard_pair (path := [true, false, true]) branch1011 branch1010
private theorem branch110 : ok [true, true, false] := shard_pair (path := [true, true, false]) branch1101 branch1100
private theorem branch111 : ok [true, true, true] := shard_pair (path := [true, true, true]) branch1111 branch1110
private theorem branch00 : ok [false, false] := shard_pair (path := [false, false]) branch001 branch000
private theorem branch01 : ok [false, true] := shard_pair (path := [false, true]) branch011 branch010
private theorem branch10 : ok [true, false] := shard_pair (path := [true, false]) branch101 branch100
private theorem branch11 : ok [true, true] := shard_pair (path := [true, true]) branch111 branch110
private theorem branch0 : ok [false] := shard_pair (path := [false]) branch01 branch00
private theorem branch1 : ok [true] := shard_pair (path := [true]) branch11 branch10
private theorem branchTop : ok [] := shard_pair (path := []) branch1 branch0

/-- Six arbitrary checker-compatible admissions cannot reach depth eight. -/
theorem sixAdmissions : BoundedDepth 6 8 :=
  Prefix.Rows.bounded_of_check ((empty_shard 6 8 512 0 none [] []).symm.trans branchTop)

theorem fiftyTwo_le_period {s o P v} (finite : FinitePaint s) (h : Translates s o P v) :
    52 ≤ P := period_of_boundedDepth sixAdmissions (by decide) finite h

end Highway.Crossing
