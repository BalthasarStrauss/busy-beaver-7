(* BSIM7_17675.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17675) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72383044103865 ops=24865654 p=12 *)
Lemma bsim_17675_00 : halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LF0LG_0LA0RA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24865670). vm_cast_no_check (eq_refl (Some true)). Qed.
