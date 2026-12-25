(* BSIM7_993.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 993) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76591374633360 ops=34789061 p=12 *)
Lemma bsim_993_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_1LC---_1RF0LG_1RE1LF_0LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34789077). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=63852871243745 ops=34796336 p=12 *)
Lemma bsim_993_01 : halts (TM_from_str "1RB1LG_0RC0RE_1RD0LA_1LE1RB_1RC1LF_1RC---_0RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34796352). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51082726305557 ops=34796453 p=12 *)
Lemma bsim_993_02 : halts (TM_from_str "1RB0RG_0LC1RA_1LF1RD_0RE0RF_1RC0LA_0RB0LF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34796469). vm_cast_no_check (eq_refl (Some true)). Qed.
