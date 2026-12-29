(* BSIM7_3881.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84050988380716 ops=35243891 p=12 *)
Lemma bsim_3881_00 : halts (TM_from_str "1RB0RC_1LA0LD_---1LB_0LG1LE_1RF1LB_0RD0RF_1RB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35243907). vm_cast_no_check (eq_refl (Some true)). Qed.
