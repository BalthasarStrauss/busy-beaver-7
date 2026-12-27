(* BSIM7_8152.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37662231727677 ops=36945292 p=12 *)
Lemma bsim_8152_00 : halts (TM_from_str "1RB0LD_1LC0LB_1RD0LB_1RE0RC_0LF1RF_0RC0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36945308). vm_cast_no_check (eq_refl (Some true)). Qed.
