(* BSIM7_15050.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15050) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25092460727498 ops=23235456 p=10 *)
Lemma bsim_15050_00 : halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1RB0RD_0LF1LG_1LC1RF_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23235472). vm_cast_no_check (eq_refl (Some true)). Qed.
