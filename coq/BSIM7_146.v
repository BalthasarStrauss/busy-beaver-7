(* BSIM7_146.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48559741572225 ops=21833716 p=12 *)
Lemma bsim_146_00 : halts (TM_from_str "1RB1LB_1LA0LC_0LG1LD_1LE0LF_0RF1RE_1RB1RE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21833732). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26454077328696 ops=29158807 p=12 *)
Lemma bsim_146_01 : halts (TM_from_str "1RB0RE_1RC0RB_1LD1RG_0RB1LE_1RA0LF_1LE0LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29158823). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=190771574744848 ops=45271954 p=12 *)
Lemma bsim_146_02 : halts (TM_from_str "1RB1LD_0RC1RF_0LD0RB_1LE0LE_0LF1RC_1RA0RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45271970). vm_cast_no_check (eq_refl (Some true)). Qed.
