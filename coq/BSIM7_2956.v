(* BSIM7_2956.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2956) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42218701640579 ops=24322695 p=12 *)
Lemma bsim_2956_00 : halts (TM_from_str "1RB1RG_0LC---_1LD1LC_1RE0LF_0RA1RD_1LC0RD_1LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24322711). vm_cast_no_check (eq_refl (Some true)). Qed.
