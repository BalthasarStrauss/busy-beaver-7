(* BSIM7_046.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 46) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16115846888 ops=309888 p=12 *)
Lemma bsim_046_00 : halts (TM_from_str "1RB1LF_1LC0RA_0LD1LC_1LE1RD_1LA0LA_0RB0LG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 309904). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19000461755 ops=312442 p=12 *)
Lemma bsim_046_01 : halts (TM_from_str "1RB0RC_1RC0RG_1RD0LC_1LE1RF_---1LC_1LD0RA_0RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 312458). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13987423064 ops=316937 p=12 *)
Lemma bsim_046_02 : halts (TM_from_str "1RB0LA_1RC0RB_1LD1RE_---1LE_0LF1LA_0LG1RB_1LB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 316953). vm_cast_no_check (eq_refl (Some true)). Qed.
