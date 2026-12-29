(* BSIM7_131.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 131) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10759448407 ops=463459 p=12 *)
Lemma bsim_131_00 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1LG_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10759448407 ops=463459 p=12 *)
Lemma bsim_131_01 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1RG_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10759590478 ops=463459 p=12 *)
Lemma bsim_131_02 : halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0LE---_1LB1RF_0RE0RF_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some true)). Qed.
