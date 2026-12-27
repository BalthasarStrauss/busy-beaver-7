(* BSIM7_8167.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8167) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=322944471508 ops=37571590 p=8 *)
Lemma bsim_8167_00 : halts (TM_from_str "1RB1RE_1LC0RG_1LD0LB_0RA0LC_1RD1RF_0RE0RF_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37571606). vm_cast_no_check (eq_refl (Some true)). Qed.
