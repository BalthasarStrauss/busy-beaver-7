(* BSIM7_743.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 743) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123126464936 ops=1507568 p=12 *)
Lemma bsim_743_00 : halts (TM_from_str "1RB1LE_1LC0RG_1RE1LD_0LB0LG_0LF0RE_0RC1LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507584). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123126464930 ops=1507568 p=12 *)
Lemma bsim_743_01 : halts (TM_from_str "1RB1LF_1LC0RG_1RE1LD_0LB0LG_0LF0RE_0RC1LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507584). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123126464944 ops=1507568 p=12 *)
Lemma bsim_743_02 : halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_1RE0LD_1LA0RF_1LC---_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507584). vm_cast_no_check (eq_refl (Some true)). Qed.
