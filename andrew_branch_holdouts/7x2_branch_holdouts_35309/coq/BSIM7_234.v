(* BSIM7_234.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12387669502 ops=498574 p=12 *)
Lemma bsim_234_00 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA0RG_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387669502 ops=498574 p=12 *)
Lemma bsim_234_01 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387669502 ops=498574 p=12 *)
Lemma bsim_234_02 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1RG_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some true)). Qed.
