(* BSIM7_4371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082745879038 ops=34796451 p=12 *)
Lemma bsim_4371_00 : halts (TM_from_str "1RB0LC_0LC1RG_1LF1RD_0RE0RF_1RC1LG_0RB0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34796467). vm_cast_no_check (eq_refl (Some true)). Qed.
