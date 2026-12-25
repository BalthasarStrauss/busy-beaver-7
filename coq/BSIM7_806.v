(* BSIM7_806.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 806) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29466177221297 ops=26531860 p=10 *)
Lemma bsim_806_00 : halts (TM_from_str "1RB0RG_1LB0RC_0RE0LD_1LC1LF_1RF1RA_1LD1RB_---0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26531876). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12851182125984 ops=26886439 p=12 *)
Lemma bsim_806_01 : halts (TM_from_str "1RB1RD_1LC1LG_0LD1LB_1RE1LF_0RA0RE_---0RA_0LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26886455). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=185614220448 ops=27725571 p=9 *)
Lemma bsim_806_02 : halts (TM_from_str "1RB0LG_0RC1LA_1RD0LE_1LE1RF_1LC0LE_0RG---_0RB0LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27725587). vm_cast_no_check (eq_refl (Some true)). Qed.
