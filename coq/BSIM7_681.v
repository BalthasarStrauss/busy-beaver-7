(* BSIM7_681.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 681) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100537413553 ops=23614705 p=9 *)
Lemma bsim_681_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RF1LD_0LE---_0LF1LG_0LB1RF_1RA1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23614721). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76804306653 ops=23620760 p=12 *)
Lemma bsim_681_01 : halts (TM_from_str "1RB0RD_1RC0RF_1LA1RB_---1LE_1LF1LB_1RG1LG_0LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23620776). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31622702217851 ops=23646371 p=12 *)
Lemma bsim_681_02 : halts (TM_from_str "1RB1LF_1RC1RG_1RD0LF_1RE0RA_1LF---_0RF0LA_1LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23646387). vm_cast_no_check (eq_refl (Some true)). Qed.
