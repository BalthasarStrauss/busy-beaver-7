(* BSIM7_12770.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12770) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29820584685962 ops=20475576 p=12 *)
Lemma bsim_12770_00 : halts (TM_from_str "1RB1LB_0RC1RG_0RD0RG_1LE1RG_0LF0LE_1LC---_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20475592). vm_cast_no_check (eq_refl (Some true)). Qed.
