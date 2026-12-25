(* BSIM7_000.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 0) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57947489483149 ops=20017893 p=12 *)
Lemma bsim_000_00 : halts (TM_from_str "1RB---_1LC0LB_1RE1RD_1RE1LB_1RF0RD_0RG0RB_0LG1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20017909). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=63673143893 ops=20194292 p=12 *)
Lemma bsim_000_01 : halts (TM_from_str "1RB1LD_0LC0RC_0RG1RD_1LA1LE_0LG0RF_---1RC_1LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20194308). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=181757801734 ops=20270131 p=12 *)
Lemma bsim_000_02 : halts (TM_from_str "1RB0LE_0LC1RA_0RC1LD_1RB1LD_0LF1LA_1RC0LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20270147). vm_cast_no_check (eq_refl (Some true)). Qed.
