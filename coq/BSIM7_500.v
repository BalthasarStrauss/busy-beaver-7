(* BSIM7_500.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 500) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43764131643 ops=21118421 p=12 *)
Lemma bsim_500_00 : halts (TM_from_str "1RB0LD_1LB1LC_1LA1RC_1LF1LE_0LG0RA_1RE0RC_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21118437). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34494856174 ops=21322637 p=12 *)
Lemma bsim_500_01 : halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_0LE1LD_1RA1LA_0RG0RB_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21322653). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=52119594810 ops=21513620 p=12 *)
Lemma bsim_500_02 : halts (TM_from_str "1RB0RF_1LC1LD_1RE1LD_0LC0LA_0LF1RC_1RA1LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21513636). vm_cast_no_check (eq_refl (Some true)). Qed.
