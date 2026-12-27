(* BSIM7_9979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69737755631114 ops=43696633 p=10 *)
Lemma bsim_9979_00 : halts (TM_from_str "1RB1LF_0RC1LE_0LD1RB_1LB1LA_0LD0LA_0RD0LG_0LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43696649). vm_cast_no_check (eq_refl (Some true)). Qed.
