(* BSIM7_279.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51121633673510 ops=23229799 p=12 *)
Lemma bsim_279_00 : halts (TM_from_str "1RB1LG_0RC---_1RD0RA_1LE0RD_0RF0LF_0LA1RD_1RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23229815). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26857415182626 ops=25490151 p=12 *)
Lemma bsim_279_01 : halts (TM_from_str "1RB1LD_0LC1RD_---1LA_0LE1RG_0RC1LF_0LG1LE_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25490167). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76624216683276 ops=45779238 p=12 *)
Lemma bsim_279_02 : halts (TM_from_str "1RB1RF_0RC0LC_1LD0LF_1LE0RB_0RA0RB_1RE0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45779254). vm_cast_no_check (eq_refl (Some true)). Qed.
