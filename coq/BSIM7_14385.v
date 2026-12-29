(* BSIM7_14385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31270130555097 ops=25020092 p=12 *)
Lemma bsim_14385_00 : halts (TM_from_str "1RB---_0LC1LB_1RD0LB_0RE0RD_1LA0RF_1LF1LG_1RD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25020108). vm_cast_no_check (eq_refl (Some true)). Qed.
