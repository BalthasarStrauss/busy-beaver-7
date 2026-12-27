(* BSIM7_5442.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5442) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11129145409819 ops=32067315 p=12 *)
Lemma bsim_5442_00 : halts (TM_from_str "1RB0RB_1LC0RE_1LB0RD_1RF1LE_0LD1RG_1RA---_0RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32067331). vm_cast_no_check (eq_refl (Some true)). Qed.
