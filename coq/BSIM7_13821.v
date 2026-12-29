(* BSIM7_13821.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117634878259450 ops=22278223 p=12 *)
Lemma bsim_13821_00 : halts (TM_from_str "1RB1LE_1LC0RA_1RF1LD_1RD0LA_0LB1LG_1LC0RC_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22278239). vm_cast_no_check (eq_refl (Some true)). Qed.
