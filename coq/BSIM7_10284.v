(* BSIM7_10284.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10284) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130388987522554 ops=43896962 p=12 *)
Lemma bsim_10284_00 : halts (TM_from_str "1RB0LE_1LC0RG_1LD0LC_0RA0LC_1RF---_0RA0RB_1LF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43896978). vm_cast_no_check (eq_refl (Some true)). Qed.
