(* BSIM7_12804.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12804) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12353709186078 ops=24428661 p=8 *)
Lemma bsim_12804_00 : halts (TM_from_str "1RB0RB_0LC1LB_1RC1RD_1LE1LG_1LA0LF_0RD0LD_---0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24428677). vm_cast_no_check (eq_refl (Some true)). Qed.
