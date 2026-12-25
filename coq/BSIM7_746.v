(* BSIM7_746.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34315231729306 ops=31687018 p=4 *)
Lemma bsim_746_00 : halts (TM_from_str "1RB1RC_1RC---_1RD0LF_1RE0RA_1LC1RG_0LC1LF_1RG0RC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 31687034). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=216012074447683 ops=31743159 p=12 *)
Lemma bsim_746_01 : halts (TM_from_str "1RB1RE_1LC0RB_1LD0LC_1RA0RB_0RF1RA_1LA1RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31743175). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=717121963032 ops=31952294 p=6 *)
Lemma bsim_746_02 : halts (TM_from_str "1RB1RB_1LC0RD_1LD1LD_1RE1LG_---0RF_1RA1LD_0LC0LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31952310). vm_cast_no_check (eq_refl (Some true)). Qed.
