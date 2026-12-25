(* BSIM7_914.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78743518741751 ops=21418883 p=7 *)
Lemma bsim_914_00 : halts (TM_from_str "1RB1LG_1LC0RG_1RF0LD_0LE---_0LF1LE_1LC0RA_0RB1LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21418899). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=78743691267322 ops=21418897 p=7 *)
Lemma bsim_914_01 : halts (TM_from_str "1RB0LG_1LC0RE_1RB0LD_1LA1RG_0RF---_0RC1RF_0LA1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21418913). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10483173140228 ops=21471850 p=12 *)
Lemma bsim_914_02 : halts (TM_from_str "1RB1LA_0RC1RF_1RD0RG_1RE0LB_1LF0LE_0RA0LE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21471866). vm_cast_no_check (eq_refl (Some true)). Qed.
