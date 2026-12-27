(* BSIM7_10175.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10175) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=795306753127 ops=37833237 p=6 *)
Lemma bsim_10175_00 : halts (TM_from_str "1RB0LG_0LB1RC_1RD0LE_1LC0RA_1RF0LD_1RC0LA_1LF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 37833253). vm_cast_no_check (eq_refl (Some true)). Qed.
