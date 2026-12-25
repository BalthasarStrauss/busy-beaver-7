(* BSIM7_288.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 288) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=598056709842 ops=48110405 p=12 *)
Lemma bsim_288_00 : halts (TM_from_str "1RB---_0RC1LF_0LD0RA_1LE1LB_1RC0LF_0LG0RD_0LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=823565188444347 ops=71507641 p=10 *)
Lemma bsim_288_01 : halts (TM_from_str "1RB0LE_0RC0RA_1RD0RG_1LE0LF_0RD0LD_1LA1RG_0RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 71507657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=196032445798989 ops=78275955 p=10 *)
Lemma bsim_288_02 : halts (TM_from_str "1RB1RD_1LC1LB_1RD0LB_1RA1RE_0LA0RF_1RG1RF_---0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 78275971). vm_cast_no_check (eq_refl (Some true)). Qed.
