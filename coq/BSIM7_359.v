(* BSIM7_359.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 359) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1909815603782 ops=21613758 p=10 *)
Lemma bsim_359_00 : halts (TM_from_str "1RB1LA_1LC1LG_1RD0LB_0RA0LE_1RG1RF_0RE---_0RC0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21613774). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=69333485289 ops=25795310 p=12 *)
Lemma bsim_359_01 : halts (TM_from_str "1RB0LC_1RC1LF_1RD1LD_1LA1RE_0RG0RB_0LB1RC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25795326). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92120936578540 ops=33605834 p=12 *)
Lemma bsim_359_02 : halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_1LF1LC_0RC1LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605850). vm_cast_no_check (eq_refl (Some true)). Qed.
