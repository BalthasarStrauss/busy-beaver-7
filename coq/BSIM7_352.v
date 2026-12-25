(* BSIM7_352.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52305412597005 ops=29093003 p=10 *)
Lemma bsim_352_00 : halts (TM_from_str "1RB0RG_1RC0RD_1LD1RA_---1LE_1RC0LF_0RE0LE_1RA0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29093019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=117725864568045 ops=34056144 p=12 *)
Lemma bsim_352_01 : halts (TM_from_str "1RB---_0RC0RB_1LD1LA_0LE1LB_1LF0LB_1LG0LG_0RD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34056160). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1196022145985 ops=48018738 p=12 *)
Lemma bsim_352_02 : halts (TM_from_str "1RB0LG_1LC0RD_0RE0RD_1LF1LE_0RF0LD_1LA0LC_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018754). vm_cast_no_check (eq_refl (Some true)). Qed.
