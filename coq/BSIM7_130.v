(* BSIM7_130.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 130) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=194723689258951 ops=62074892 p=12 *)
Lemma bsim_130_00 : halts (TM_from_str "1RB0RF_0RC1RE_1LD1RG_1LE0LD_1RF1LD_1RA1RB_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62074908). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=498015409216341 ops=67905829 p=12 *)
Lemma bsim_130_01 : halts (TM_from_str "1RB0RG_1LB0LC_1RD0LE_1RC---_0LC0RF_1RG1LA_1LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 67905845). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=545495602694290 ops=85328498 p=10 *)
Lemma bsim_130_02 : halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_0LA0LA_0RF0RG_1RA1RF_---0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 85328514). vm_cast_no_check (eq_refl (Some true)). Qed.
