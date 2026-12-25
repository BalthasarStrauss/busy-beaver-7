(* BSIM7_796.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66227052859 ops=22379501 p=12 *)
Lemma bsim_796_00 : halts (TM_from_str "1RB1RC_1LA1RA_0RA0LD_1LF1LE_0LC0LA_1LG1RF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14535462458433 ops=22574121 p=9 *)
Lemma bsim_796_01 : halts (TM_from_str "1RB---_1RC0RB_1LD0RE_0LF1LC_1RB1LD_1LG0LA_1LE0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22574137). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46810977136855 ops=22757232 p=12 *)
Lemma bsim_796_02 : halts (TM_from_str "1RB---_1RC1LB_1LD1RG_0RF0LE_0LC1LE_0RA0RA_1RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22757248). vm_cast_no_check (eq_refl (Some true)). Qed.
