(* BSIM7_305.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16796342805 ops=579186 p=12 *)
Lemma bsim_305_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LG0LE_0LF---_1RA1RB_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 579202). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39152757495 ops=579808 p=8 *)
Lemma bsim_305_01 : halts (TM_from_str "1RB1RD_1LC0LF_0RA0LB_0RE1RA_0RG1RF_1LB1RC_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 579824). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=40002745990 ops=585865 p=12 *)
Lemma bsim_305_02 : halts (TM_from_str "1RB0RE_1LC1RG_1LG1LD_1RA1RF_0RD1RE_0RC0LF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 585881). vm_cast_no_check (eq_refl (Some true)). Qed.
