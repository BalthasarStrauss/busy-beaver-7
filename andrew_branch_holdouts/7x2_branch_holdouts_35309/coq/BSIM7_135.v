(* BSIM7_135.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 135) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10760726760 ops=463484 p=12 *)
Lemma bsim_135_00 : halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RD_0LA1LE_1RE0LG_0LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463500). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10760726760 ops=463484 p=12 *)
Lemma bsim_135_01 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0RE---_0LA1LE_1RE0LG_0LF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463500). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18738967536 ops=468436 p=8 *)
Lemma bsim_135_02 : halts (TM_from_str "1RB0RC_1LC0RE_0LD1LB_1RA0LG_1RF0LB_1RA0RF_0RC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 468452). vm_cast_no_check (eq_refl (Some true)). Qed.
