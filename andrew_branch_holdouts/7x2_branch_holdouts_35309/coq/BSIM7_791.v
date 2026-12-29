(* BSIM7_791.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153905718945 ops=1526278 p=12 *)
Lemma bsim_791_00 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE---_0LA0LB_1RA0RG_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526294). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153906839987 ops=1526279 p=12 *)
Lemma bsim_791_01 : halts (TM_from_str "1RB0LA_0RC---_0LD0LE_1LA0RF_1RC0RB_1RG1RE_1RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526295). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153906839985 ops=1526279 p=12 *)
Lemma bsim_791_02 : halts (TM_from_str "1RB1LC_1LC0RG_1RD0LC_0RE---_0LB0LF_1RE0RD_1RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526295). vm_cast_no_check (eq_refl (Some true)). Qed.
