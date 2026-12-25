(* BSIM7_029.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 29) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115586342323309 ops=34270135 p=12 *)
Lemma bsim_029_00 : halts (TM_from_str "1RB1RG_1LC1LD_0LD1LB_1LE0RG_1LF0RC_0RA---_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34270151). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=94282495313106 ops=34270742 p=10 *)
Lemma bsim_029_01 : halts (TM_from_str "1RB---_1LC1RG_1LD0LC_1RE1LA_0LD0RF_1RE0RF_1LG0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34270758). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42893930850140 ops=34276724 p=12 *)
Lemma bsim_029_02 : halts (TM_from_str "1RB0RA_1LC0RE_0LD1LC_1RA1LF_1RF1LD_0RG1LB_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34276740). vm_cast_no_check (eq_refl (Some true)). Qed.
