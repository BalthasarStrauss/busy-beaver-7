(* BSIM7_824.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21100836688 ops=37799468 p=12 *)
Lemma bsim_824_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_1RF0LE_1RD1LF_1RA0RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37799484). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128669936471007 ops=37822746 p=12 *)
Lemma bsim_824_01 : halts (TM_from_str "1RB0RC_1RC0LD_1LD0RF_1LE1RA_1RG0LC_0RG1LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37822762). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=132416758144591 ops=37832171 p=12 *)
Lemma bsim_824_02 : halts (TM_from_str "1RB0LC_1RC0RA_1RD1RF_1LE1RA_1LB0LE_1RG---_0RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37832187). vm_cast_no_check (eq_refl (Some true)). Qed.
