(* BSIM7_217.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 217) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142216111219192 ops=23042101 p=12 *)
Lemma bsim_217_00 : halts (TM_from_str "1RB0LD_0LC0RB_1RD1LC_1LC1LE_---1LF_0LG1LA_0RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=597974527348 ops=48743248 p=12 *)
Lemma bsim_217_01 : halts (TM_from_str "1RB0RA_1LC1RG_1RA1LD_0LE---_0LF1LC_0LB0RA_0LF1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=598029277992 ops=48743248 p=12 *)
Lemma bsim_217_02 : halts (TM_from_str "1RB0RA_1LC1RG_1RA1LD_0LE---_0LF1LC_0LB1RF_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.
