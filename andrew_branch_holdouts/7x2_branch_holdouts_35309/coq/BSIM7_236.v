(* BSIM7_236.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12387669502 ops=498574 p=12 *)
Lemma bsim_236_00 : halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0LD_1RF0RB_---1RA_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387669502 ops=498574 p=12 *)
Lemma bsim_236_01 : halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0LD_1RF0RB_---1RA_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387466319 ops=498574 p=12 *)
Lemma bsim_236_02 : halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0LD_1RC0RF_---0LC_0RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some true)). Qed.
