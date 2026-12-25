(* BSIM7_018.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58953060795 ops=26834825 p=12 *)
Lemma bsim_018_00 : halts (TM_from_str "1RB1RD_1LC0LA_1RD1LC_1RA1LE_1RF0LD_---1RG_0RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26834841). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54339641846 ops=26949178 p=12 *)
Lemma bsim_018_01 : halts (TM_from_str "1RB1LD_1RC1RE_1RD0RB_0RE0LA_1LF0LG_0LG---_1RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26949194). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301725273830 ops=27083432 p=12 *)
Lemma bsim_018_02 : halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1LB_0LG---_0LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.
