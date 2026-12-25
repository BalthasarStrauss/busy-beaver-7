(* BSIM7_509.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 509) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36596231874 ops=23227616 p=12 *)
Lemma bsim_509_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LA1RB_1RE1LF_0RB1LG_0LD1RB_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227632). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36596231873 ops=23227628 p=12 *)
Lemma bsim_509_01 : halts (TM_from_str "1RB0LC_1LA0RD_1LD1RF_0LE1RG_1RA0LC_0RC1LE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36602024437 ops=23227628 p=12 *)
Lemma bsim_509_02 : halts (TM_from_str "1RB1RB_1LC0RE_1RA0LD_1LE1RF_0LC1RG_0RD0LA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
