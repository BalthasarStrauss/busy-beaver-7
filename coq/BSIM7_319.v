(* BSIM7_319.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 319) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45305532053 ops=21936094 p=12 *)
Lemma bsim_319_00 : halts (TM_from_str "1RB0LB_1LC1RE_1RD1LC_1LF1LE_1RA0LD_1RG1RC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21936110). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17638651955594 ops=25823335 p=12 *)
Lemma bsim_319_01 : halts (TM_from_str "1RB0LG_1LC1RG_0LE1RD_0RE0RB_1RA1RF_1LB---_0RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25823351). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46405717577103 ops=28612239 p=8 *)
Lemma bsim_319_02 : halts (TM_from_str "1RB0RA_0LC0LF_0RF1LD_1LE1LF_1LB---_0LG1RG_1RA1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28612255). vm_cast_no_check (eq_refl (Some true)). Qed.
