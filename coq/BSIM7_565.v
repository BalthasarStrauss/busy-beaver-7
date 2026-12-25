(* BSIM7_565.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106955316609 ops=46124134 p=12 *)
Lemma bsim_565_00 : halts (TM_from_str "1RB0LE_1LC1RB_1LE1LD_1LC0RF_1LA1LG_1LE1RD_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46124150). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=196043431221 ops=47732762 p=12 *)
Lemma bsim_565_01 : halts (TM_from_str "1RB1RE_1RC0LD_1RD0RG_1LE0RF_1LB1LD_1LD1RA_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47732778). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83735567739 ops=48018730 p=12 *)
Lemma bsim_565_02 : halts (TM_from_str "1RB0LB_1LC1RA_1LE1LD_1LC1RF_1RA1LF_0LG0RD_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018746). vm_cast_no_check (eq_refl (Some true)). Qed.
