(* BSIM7_780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111607829022 ops=1698603241 p=12 *)
Lemma bsim_780_00 : halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RF0RE_1LF0RC_1LA1LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1698603257). vm_cast_no_check (eq_refl (Some true)). Qed.
