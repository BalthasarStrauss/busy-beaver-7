(* BSIM7_745.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672578464925 ops=31518093 p=7 *)
Lemma bsim_745_00 : halts (TM_from_str "1RB0LD_1RC1RF_1LA0RC_0LF1LE_1LA---_0RG1LC_1LF0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31518109). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=138538578346837 ops=31557111 p=12 *)
Lemma bsim_745_01 : halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_1LD1RA_1LF0LA_1RC0LD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31557127). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123206511703631 ops=31616629 p=12 *)
Lemma bsim_745_02 : halts (TM_from_str "1RB0LF_1LC0RF_0RA1LD_0LE1LG_1LA1RB_0LC0RB_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31616645). vm_cast_no_check (eq_refl (Some true)). Qed.
