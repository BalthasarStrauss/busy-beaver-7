(* BSIM7_12988.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12988) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12573207469568 ops=24664960 p=4 *)
Lemma bsim_12988_00 : halts (TM_from_str "1RB0LC_0RC1RC_1LD1RB_1LA0LE_0LB1RF_0LF0RG_1RE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 24664976). vm_cast_no_check (eq_refl (Some true)). Qed.
