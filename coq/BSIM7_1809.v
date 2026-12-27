(* BSIM7_1809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47939090257 ops=26423265 p=12 *)
Lemma bsim_1809_00 : halts (TM_from_str "1RB1LC_0LA1RE_1RD1LB_1LG1RA_0RD1RF_0RE0RC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26423281). vm_cast_no_check (eq_refl (Some true)). Qed.
