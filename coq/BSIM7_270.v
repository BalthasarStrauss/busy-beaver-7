(* BSIM7_270.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 270) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61572693099257 ops=21038073 p=12 *)
Lemma bsim_270_00 : halts (TM_from_str "1RB1LE_1RC0RE_1RD0RE_0LC---_1LF1RB_1LG1LD_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21038089). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=140737572242895 ops=21111083 p=12 *)
Lemma bsim_270_01 : halts (TM_from_str "1RB1RA_1RC1RF_1RD0RA_1RE---_1LB0LF_1LA1LG_0LB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21111099). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=24339176836430 ops=23888478 p=12 *)
Lemma bsim_270_02 : halts (TM_from_str "1RB1LF_1RC0RB_1LC0LD_1LF0RE_0RC1LG_1LA1LE_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23888494). vm_cast_no_check (eq_refl (Some true)). Qed.
