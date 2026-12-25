(* BSIM7_852.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110948818088107 ops=47245456 p=12 *)
Lemma bsim_852_00 : halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_0LE1LD_1RF1LF_1LG0LA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47245472). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108835453490650 ops=47249114 p=12 *)
Lemma bsim_852_01 : halts (TM_from_str "1RB0RE_1RC1LB_1LD0RG_---0LA_1LF0LE_1LA1LD_0LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47249130). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=334008430094641 ops=47268965 p=12 *)
Lemma bsim_852_02 : halts (TM_from_str "1RB0LB_1LC0RG_1LD0LC_1RE0RA_0RB1RF_1RE0RD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47268981). vm_cast_no_check (eq_refl (Some true)). Qed.
