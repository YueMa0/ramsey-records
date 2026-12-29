/- The tables of the construction, as packed numbers, least significant entry first.
   Kind 0 is the ordinary kind of old vertex, with seven positions; kinds 1 to 4 have an eighth position.
   Nothing is assumed about them: the kernel computes every property that is used (Finite, Rectangle, Common). -/
import RamseyRecords.Colour
namespace RamseyRecords
abbrev Kind := Fin 5
abbrev Pos := Fin 8
abbrev Slot := Fin 3
abbrev Code := Kind × Pos
def valid (i : Kind) (x : Pos) : Bool := i != 0 || x != 7
def allowed (i j : Kind) : Bool := i == 0 || i != j
def intern : ℕ := 200447094498731862154673196763197989296564884342283227098325577432421789893010376261920887539010
def bridges : ℕ := 2221673677268892417213845995302958146484267314154545584966163961389184894481589214454245071036996633997088901457785031381448411991316995343369893280427381602813943875803024210221833668783972840006239703942449744206779352323174469214900594196405328154685000050313861848494491161262645733043465148738288266501317107888376774364564564199906248618348348903602970321405429900899721664527639842405664014085214743028201208871159925263773568392175782248845888701775311389
def colors : ℕ := 799567871064752839992452
def pairs : ℕ := 349175494314788296123827589839715506366371142117722285118185814307182000951951851597960577062337132563187702706946282651899602467687269737196672139795536660317524496317720170789106033363280
def selects : ℕ := 23915078376964682299042547138560

def ptr (i : Kind) (x : Pos) := 8*i.val + x.val
def within (i : Kind) (x y : Pos) : Bool :=
  intern.testBit (8 * ptr i x + y.val)
def step (i j : Kind) (x y : Pos) : Bool :=
  bridges.testBit (8 * (8*(5*i.val+j.val)+x.val) + y.val)
def mark (i : Kind) (x : Pos) : Slot :=
  ⟨((colors >>> (2*ptr i x)) % 4) % 3,by omega⟩
def miss (i : Kind) (x y : Pos) : Slot :=
  ⟨((pairs >>> (2*(8*ptr i x + y.val))) % 4) % 3,by omega⟩
def picked (t : Fin 7) (i : Kind) : Pos :=
  ⟨(selects >>> (3*(5*t.val+i.val))) % 8,by omega⟩

end RamseyRecords
