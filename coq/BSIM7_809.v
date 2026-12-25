(* BSIM7_809.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13527416290292 ops=29360278 p=12 *)
Lemma bsim_809_00 : halts (TM_from_str "1RB1RE_1LC0LB_1RD0LB_0RA0LA_1LE0RF_0RG1RC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29360294). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10145646678064 ops=29360278 p=12 *)
Lemma bsim_809_01 : halts (TM_from_str "1RB1RE_1LC0LB_1RD0LB_0RA1LE_1LG0RF_0RD1RC_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29360294). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58773890379761 ops=29471573 p=12 *)
Lemma bsim_809_02 : halts (TM_from_str "1RB1RD_0RC0RG_1RD0LA_1LE0RF_0LA0LE_0LA1RA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.
