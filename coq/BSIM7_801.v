(* BSIM7_801.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 801) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61102340123857 ops=25026000 p=12 *)
Lemma bsim_801_00 : halts (TM_from_str "1RB0RA_1LC1RA_0RG1LD_1LE1LG_1LF---_0LB1LF_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25026016). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301545669565 ops=25172760 p=12 *)
Lemma bsim_801_01 : halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LF0LE_1LB0LE_1RA1LG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301545669565 ops=25172760 p=12 *)
Lemma bsim_801_02 : halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LF0LE_1LB0LE_1RB1LG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
