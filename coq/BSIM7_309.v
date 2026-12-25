(* BSIM7_309.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=429199125744 ops=80856950 p=12 *)
Lemma bsim_309_00 : halts (TM_from_str "1RB0LC_1LC1RA_1LG1LD_1LE0LF_1RF1RA_0LB0RE_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 80856966). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28322771634791 ops=83182005 p=6 *)
Lemma bsim_309_01 : halts (TM_from_str "1RB1LF_0LC0RA_1LD0RD_1RC1LE_0LF---_1LB1RG_1RA0LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 83182021). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=490666635393385 ops=83210528 p=12 *)
Lemma bsim_309_02 : halts (TM_from_str "1RB1LF_1RC---_0RD0RF_1LE1RC_0LA0LB_0LA0LG_0RE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 83210544). vm_cast_no_check (eq_refl (Some true)). Qed.
