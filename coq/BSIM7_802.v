(* BSIM7_802.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 802) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301637382699 ops=25172760 p=12 *)
Lemma bsim_802_00 : halts (TM_from_str "1RB1LF_1LC0RA_0LE0RD_1LB0LD_1LA1LG_0RB---_0RD1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301545669565 ops=25172760 p=12 *)
Lemma bsim_802_01 : halts (TM_from_str "1RB1LG_1LC0RF_0LE0RD_1LB0LD_1LA0LD_1RB0RF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33891245347910 ops=25633738 p=12 *)
Lemma bsim_802_02 : halts (TM_from_str "1RB0LE_1RC---_1LC0RD_0RG1RE_1LF1LG_1RE1LD_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633754). vm_cast_no_check (eq_refl (Some true)). Qed.
