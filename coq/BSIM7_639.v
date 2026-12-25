(* BSIM7_639.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 639) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16126082947763 ops=22878642 p=9 *)
Lemma bsim_639_00 : halts (TM_from_str "1RB0LD_0RC1RA_1LC0RA_1LE0LF_0LA0LE_---1RG_1LG1LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22878658). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=23304061615427 ops=23058670 p=8 *)
Lemma bsim_639_01 : halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_0LC1LD_1LE1RF_---1RA_0LC1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23058686). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51692681275621 ops=23322181 p=12 *)
Lemma bsim_639_02 : halts (TM_from_str "1RB1RG_1RC0LB_1RD0RA_1RE---_1LF0RE_0LA0LG_0LF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23322197). vm_cast_no_check (eq_refl (Some true)). Qed.
