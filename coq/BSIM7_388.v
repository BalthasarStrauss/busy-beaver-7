(* BSIM7_388.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 388) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=316175157100 ops=81800417 p=12 *)
Lemma bsim_388_00 : halts (TM_from_str "1RB0LG_1RC0LF_1RD1RB_1LE0RC_1LA1LE_0LD1LB_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 81800433). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=394116665959 ops=84957794 p=12 *)
Lemma bsim_388_01 : halts (TM_from_str "1RB1RC_0LC1RE_1RD1LC_---0RE_1RA1RF_1RE0LG_1LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 84957810). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=320388946979 ops=89733559 p=12 *)
Lemma bsim_388_02 : halts (TM_from_str "1RB1RF_1LC1LD_1RA0RD_1RC1LE_0LD1LA_0RC1RG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 89733575). vm_cast_no_check (eq_refl (Some true)). Qed.
