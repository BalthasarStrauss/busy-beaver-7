(* BSIM7_4318.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4318) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20162827028 ops=25974536 p=4 *)
Lemma bsim_4318_00 : halts (TM_from_str "1RB1LD_1RC1LC_0LA0RF_1LG0LE_1LB1LB_0RB0LB_1LA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25974552). vm_cast_no_check (eq_refl (Some true)). Qed.
