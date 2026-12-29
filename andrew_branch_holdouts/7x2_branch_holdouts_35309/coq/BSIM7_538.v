(* BSIM7_538.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 538) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139813207072 ops=1084170 p=12 *)
Lemma bsim_538_00 : halts (TM_from_str "1RB1LG_1LC---_0LA1RD_1LE0RD_0LF1LB_0RG1LC_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084186). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108744250241 ops=1084171 p=12 *)
Lemma bsim_538_01 : halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LA0RA_0RF0LF_1LG1RD_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084187). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108744932917 ops=1084171 p=12 *)
Lemma bsim_538_02 : halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LA0RA_0RF0LF_1LG1RD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084187). vm_cast_no_check (eq_refl (Some true)). Qed.
