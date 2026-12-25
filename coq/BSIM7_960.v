(* BSIM7_960.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 960) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58961483086154 ops=23166352 p=12 *)
Lemma bsim_960_00 : halts (TM_from_str "1RB0LF_1RC0RA_0RD0RC_0RE1RE_1LF1RG_1LA0LF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23166368). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68365961226 ops=23197584 p=12 *)
Lemma bsim_960_01 : halts (TM_from_str "1RB0LC_1LC0LE_1LA1LD_1LC0RB_0RG1LF_1RE1RF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23197600). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36602024437 ops=23227628 p=12 *)
Lemma bsim_960_02 : halts (TM_from_str "1RB0LC_1LA0RD_1LD1RF_0LE1RG_1RA0LC_0RC1LD_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
