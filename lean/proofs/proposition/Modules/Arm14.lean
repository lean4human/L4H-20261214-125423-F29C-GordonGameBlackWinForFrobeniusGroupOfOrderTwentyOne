import F14W1
import F14W2
import F14W4
import F14W5
import F14W6
import F14W7
import F14W9
import F14W10
import F14W11
import F14W12
import F14W13
import F14W15
import F14W16
import F14W18
import F14W19
import F14W20
namespace Gordon
theorem root14 : Lose 9 4 16401 16640 :=
  branch (
    more 1 4 (by decide +kernel) F14W1n12 (
    more 2 10 (by decide +kernel) F14W2n12 (
    more 4 1 (by decide +kernel) F14W4n12 (
    more 5 3 (by decide +kernel) F14W5n12 (
    more 6 3 (by decide +kernel) F14W6n12 (
    more 7 2 (by decide +kernel) F14W7n12 (
    more 9 1 (by decide +kernel) F14W9n12 (
    more 10 3 (by decide +kernel) F14W10n12 (
    more 11 1 (by decide +kernel) F14W11n12 (
    more 12 16 (by decide +kernel) F14W12n12 (
    more 13 5 (by decide +kernel) F14W13n12 (
    more 15 10 (by decide +kernel) F14W15n12 (
    more 16 13 (by decide +kernel) F14W16n12 (
    more 18 4 (by decide +kernel) F14W18n13 (
    more 19 7 (by decide +kernel) F14W19n14 (
    more 20 15 (by decide +kernel) F14W20n13 (done (by decide +kernel))))))))))))))))))
theorem after14 : after 14 := opening 14 8 (by unfold gordonLegal; decide +kernel) root14
end Gordon
