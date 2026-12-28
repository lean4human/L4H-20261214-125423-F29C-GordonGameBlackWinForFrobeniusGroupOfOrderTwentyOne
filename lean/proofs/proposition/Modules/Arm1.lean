import F1W3
import F1W6
import F1W7
import F1W8
import F1W9
import F1W10
import F1W11
import F1W12
import F1W13
import F1W14
import F1W15
import F1W16
import F1W17
import F1W18
import F1W19
import F1W20
namespace Gordon
theorem root1 : Lose 9 3 11 6 :=
  branch (
    more 3 7 (by decide +kernel) F1W3n12 (
    more 6 7 (by decide +kernel) F1W6n12 (
    more 7 3 (by decide +kernel) F1W7n12 (
    more 8 3 (by decide +kernel) F1W8n12 (
    more 9 3 (by decide +kernel) F1W9n12 (
    more 10 3 (by decide +kernel) F1W10n12 (
    more 11 3 (by decide +kernel) F1W11n12 (
    more 12 3 (by decide +kernel) F1W12n12 (
    more 13 3 (by decide +kernel) F1W13n12 (
    more 14 3 (by decide +kernel) F1W14n12 (
    more 15 3 (by decide +kernel) F1W15n12 (
    more 16 3 (by decide +kernel) F1W16n12 (
    more 17 3 (by decide +kernel) F1W17n12 (
    more 18 3 (by decide +kernel) F1W18n12 (
    more 19 3 (by decide +kernel) F1W19n12 (
    more 20 3 (by decide +kernel) F1W20n12 (done (by decide +kernel))))))))))))))))))
theorem after1 : after 1 := opening 1 2 (by unfold gordonLegal; decide +kernel) root1
end Gordon
