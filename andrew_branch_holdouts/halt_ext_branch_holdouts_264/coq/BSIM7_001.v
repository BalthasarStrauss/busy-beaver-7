(* BSIM7_001.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13526176644 ops=221328 p=11 *)
Lemma bsim_001_00 : halts (TM_from_str "1RB0RB_1RC0RF_0LD1LC_0RE0LC_1RA1RF_0RG0RD_1RD---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 221344). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13526176620 ops=221328 p=11 *)
Lemma bsim_001_01 : halts (TM_from_str "1RB0RB_1RC0RF_0LD1LC_0RE0LC_1RA1RG_0RG0RD_1RD---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 221344). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16194522045 ops=340827 p=12 *)
Lemma bsim_001_02 : halts (TM_from_str "1RB---_0LC0RB_1RG1RD_1LE0LG_1LF0LD_1LC0LA_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 340843). vm_cast_no_check (eq_refl (Some true)). Qed.
