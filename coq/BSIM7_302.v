(* BSIM7_302.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 302) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=234245294569590 ops=43311801 p=12 *)
Lemma bsim_302_00 : halts (TM_from_str "1RB1LE_0LC1LG_1LA1LD_0RA0RD_1LF---_0LG0RC_0LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43311817). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=109954894424440 ops=45437491 p=12 *)
Lemma bsim_302_01 : halts (TM_from_str "1RB0LA_1RC1RG_1LC1RD_1RF0RE_0LF0RB_1LA1LC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45437507). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=512671082887 ops=48018738 p=12 *)
Lemma bsim_302_02 : halts (TM_from_str "1RB0LF_0LC0RD_1LA0RD_1RE1LE_0RB1LC_0LG---_0LB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018754). vm_cast_no_check (eq_refl (Some true)). Qed.
