(* BSIM7_2996.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2996) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=591883880655 ops=29035626 p=8 *)
Lemma bsim_2996_00 : halts (TM_from_str "1RB0RB_1RC0RA_1LD0LE_0LF0LC_0LB1RE_1RA1LG_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29035642). vm_cast_no_check (eq_refl (Some true)). Qed.
