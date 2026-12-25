(* BSIM7_436.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 436) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19008678583880 ops=22020456 p=12 *)
Lemma bsim_436_00 : halts (TM_from_str "1RB0LF_1RC1RE_1LD1RG_0RE1LD_1RB0RA_1LA1LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22020472). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62400757354 ops=30890510 p=10 *)
Lemma bsim_436_01 : halts (TM_from_str "1RB1RG_1LC0LD_1RE1LD_1LB0RF_1RF0RE_0RA0LB_---1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30890526). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=331746962555053 ops=35939692 p=8 *)
Lemma bsim_436_02 : halts (TM_from_str "1RB0LF_0LC0RD_---1LA_1LE1RA_0LF0LG_1LA1RD_1LF1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35939708). vm_cast_no_check (eq_refl (Some true)). Qed.
