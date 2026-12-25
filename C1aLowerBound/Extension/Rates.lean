module
public import C1aLowerBound.Extension.Rate00
public import C1aLowerBound.Extension.Rate01
public import C1aLowerBound.Extension.Rate02
public import C1aLowerBound.Extension.Rate03
public import C1aLowerBound.Extension.Rate04
public import C1aLowerBound.Extension.Rate05
public import C1aLowerBound.Extension.Rate06
public import C1aLowerBound.Extension.Rate07
public import C1aLowerBound.Extension.Rate08
public import C1aLowerBound.Extension.Rate09
public import C1aLowerBound.Extension.Rate10

@[expose] public section

open C1aLower.A1.M345
namespace C1aLower.A1.M345.Edge
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
def limit : Nat → Int
  | 0 => 903725708761257
  | 1 => 739900530833373
  | 2 => 613172756932544
  | 3 => 531130882154968
  | 4 => 1210204204046356
  | 5 => 986155775371290
  | 6 => 817346190004283
  | 7 => 707071798777752
  | 8 => 502431735719815
  | 9 => 601630443632646
  | 10 => 492809767751970
  | _ => 0
lemma limits {i : Nat} {e : EndpointSpec} (h : getEpSpec i = some e) : Cap e (limit i) := by
  match i with
  | 0 =>
    change some epSpec0 = some e at h
    cases Option.some.inj h
    exact rate0
  | 1 =>
    change some epSpec1 = some e at h
    cases Option.some.inj h
    exact rate1
  | 2 =>
    change some epSpec2 = some e at h
    cases Option.some.inj h
    exact rate2
  | 3 =>
    change some epSpec3 = some e at h
    cases Option.some.inj h
    exact rate3
  | 4 =>
    change some epSpec4 = some e at h
    cases Option.some.inj h
    exact rate4
  | 5 =>
    change some epSpec5 = some e at h
    cases Option.some.inj h
    exact rate5
  | 6 =>
    change some epSpec6 = some e at h
    cases Option.some.inj h
    exact rate6
  | 7 =>
    change some epSpec7 = some e at h
    cases Option.some.inj h
    exact rate7
  | 8 =>
    change some epSpec8 = some e at h
    cases Option.some.inj h
    exact rate8
  | 9 =>
    change some epSpec9 = some e at h
    cases Option.some.inj h
    exact rate9
  | 10 =>
    change some epSpec10 = some e at h
    cases Option.some.inj h
    exact rate10
  | _ + 11 => cases h

end C1aLower.A1.M345.Edge
