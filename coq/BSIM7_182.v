(* BSIM7_182.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=293517131925 ops=57964254 p=12 *)
Lemma bsim_182_00 : halts (TM_from_str "1RB1RC_0RC1RB_1LD0LE_1LA1LF_1LG0RF_1LC1RE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57964270). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17278258645 ops=59004425 p=12 *)
Lemma bsim_182_01 : halts (TM_from_str "1RB1RE_1RC0RD_0RD---_0LE0RG_1LF0LA_1RA0LE_0RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59004441). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=97355430068 ops=65854273 p=12 *)
Lemma bsim_182_02 : halts (TM_from_str "1RB1LE_0LC1RF_1RD0RC_1LA0RC_0LF---_0LG1LG_0LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65854289). vm_cast_no_check (eq_refl (Some true)). Qed.
