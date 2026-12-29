(* BSIM7_132.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 132) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10759448408 ops=463459 p=12 *)
Lemma bsim_132_00 : halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0RE---_1LB1RF_0RE0RF_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10759448408 ops=463459 p=12 *)
Lemma bsim_132_01 : halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0RE0RD_1LF1RD_0LC---_0LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10759590478 ops=463459 p=12 *)
Lemma bsim_132_02 : halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0RE0RD_1LF1RD_0RB---_0LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some true)). Qed.
