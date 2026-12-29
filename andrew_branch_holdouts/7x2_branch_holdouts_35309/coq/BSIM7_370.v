(* BSIM7_370.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 370) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38134518727 ops=693282 p=12 *)
Lemma bsim_370_00 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_0RE0RG_0LB1RA_1LD1RC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38134518729 ops=693282 p=12 *)
Lemma bsim_370_01 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_0RE0RG_0LB1RA_1LD1RC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38134518737 ops=693282 p=12 *)
Lemma bsim_370_02 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_0RE0RG_0LB1RA_1LD1RC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.
