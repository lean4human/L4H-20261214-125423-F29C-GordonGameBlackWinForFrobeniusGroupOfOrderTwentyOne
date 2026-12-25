import F7W1
import F7W2
import F7W3
import F7W4
import F7W5
import F7W6
import F7W9
import F7W11
import F7W12
import F7W13
import F7W14
import F7W15
import F7W16
import F7W18
import F7W19
import F7W20
namespace Gordon
theorem root7 : Lose 9 16 65665 384 :=
  branch (
    more 1 18 (by decide +kernel) F7W1n12 (
    more 2 20 (by decide +kernel) F7W2n12 (
    more 3 15 (by decide +kernel) F7W3n12 (
    more 4 12 (by decide +kernel) F7W4n13 (
    more 5 9 (by decide +kernel) F7W5n13 (
    more 6 5 (by decide +kernel) F7W6n12 (
    more 9 16 (by decide +kernel) F7W9n12 (
    more 11 4 (by decide +kernel) F7W11n12 (
    more 12 4 (by decide +kernel) F7W12n12 (
    more 13 4 (by decide +kernel) F7W13n12 (
    more 14 12 (by decide +kernel) F7W14n12 (
    more 15 10 (by decide +kernel) F7W15n12 (
    more 16 20 (by decide +kernel) F7W16n12 (
    more 18 2 (by decide +kernel) F7W18n12 (
    more 19 2 (by decide +kernel) F7W19n12 (
    more 20 5 (by decide +kernel) F7W20n12 (done (by decide +kernel))))))))))))))))))
theorem after7 : after 7 := opening 7 8 (by unfold gordonLegal; decide +kernel) root7
end Gordon
