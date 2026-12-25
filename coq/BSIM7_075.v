(* BSIM7_075.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 75) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128669992046765 ops=70619513 p=12 *)
Lemma bsim_075_00 : halts (TM_from_str "1RB0LF_1RC0RE_0LD0RE_0LA1LD_1LC0RD_1LG1LB_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70619529). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=185485440260 ops=70966239 p=12 *)
Lemma bsim_075_01 : halts (TM_from_str "1RB1LA_1LC0RC_1RB1RD_---1RE_1RF0LG_1LA1RE_1LC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70966255). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=461577964371283 ops=71244782 p=9 *)
Lemma bsim_075_02 : halts (TM_from_str "1RB0LG_0LC1LE_0RA1LD_1LA1RB_---1RF_1LB0RF_1RB1LF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 71244798). vm_cast_no_check (eq_refl (Some true)). Qed.
