(* BSIM7_12144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29817836704661 ops=28236185 p=12 *)
Lemma bsim_12144_00 : halts (TM_from_str "1RB0RC_0LC---_1RE1LD_1LC0RF_0RG0RD_1LF1LB_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28236201). vm_cast_no_check (eq_refl (Some true)). Qed.
