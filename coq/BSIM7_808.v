(* BSIM7_808.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 808) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35725140246821 ops=28389472 p=12 *)
Lemma bsim_808_00 : halts (TM_from_str "1RB1RA_0RC1RA_1RD1RB_1RE0LG_0LF0RB_---1LD_1LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28389488). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=37124574533611 ops=28612239 p=8 *)
Lemma bsim_808_01 : halts (TM_from_str "1RB0RA_0LC1RA_1RA1LD_1LE1LF_1LB---_0LG1LD_1RA1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28612255). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=52825175876148 ops=28904293 p=10 *)
Lemma bsim_808_02 : halts (TM_from_str "1RB0RE_1LC1LB_1RD0LB_0RG1RA_1LD1RF_0RD1RD_---1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28904309). vm_cast_no_check (eq_refl (Some true)). Qed.
