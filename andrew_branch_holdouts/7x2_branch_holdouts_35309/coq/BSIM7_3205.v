(* BSIM7_3205.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36598265037 ops=26770692 p=12 *)
Lemma bsim_3205_00 : halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_1LG0LB_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26770708). vm_cast_no_check (eq_refl (Some true)). Qed.
