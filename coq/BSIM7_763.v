(* BSIM7_763.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 763) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082748325808 ops=38473248 p=12 *)
Lemma bsim_763_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1RB_0LE0LB_1RG1LF_0LD---_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38473264). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128669913311769 ops=38585482 p=12 *)
Lemma bsim_763_01 : halts (TM_from_str "1RB0LC_1LC0RF_1LE1RD_1RA0RB_1RF0LB_0RG1RD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38585498). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=104342524424067 ops=38824652 p=12 *)
Lemma bsim_763_02 : halts (TM_from_str "1RB0LC_1RC1RB_1LD0RB_---1LE_1LG0LF_0LB1LA_1LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38824668). vm_cast_no_check (eq_refl (Some true)). Qed.
