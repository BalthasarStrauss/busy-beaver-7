(* BSIM7_055.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 55) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15178491298690 ops=52365909 p=12 *)
Lemma bsim_055_00 : halts (TM_from_str "1RB0LF_0LC0RE_1LD0LB_1LA0LC_0RB1RE_1LC0LG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52365925). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=141599993792663 ops=52463614 p=9 *)
Lemma bsim_055_01 : halts (TM_from_str "1RB1LA_0RC0RA_1RD1LE_1RE0RG_1LC0RF_---0LG_1LE1RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 52463630). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=102823948208916 ops=52721047 p=7 *)
Lemma bsim_055_02 : halts (TM_from_str "1RB---_1LC0RF_1RE1LD_0LE0RG_0RA0LD_0LE1RC_1RB0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 52721063). vm_cast_no_check (eq_refl (Some true)). Qed.
