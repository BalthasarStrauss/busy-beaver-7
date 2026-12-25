(* BSIM7_074.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 74) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=205709428488 ops=69898226 p=10 *)
Lemma bsim_074_00 : halts (TM_from_str "1RB0RG_1RC0RA_1LD1RD_0RF0LE_0LC0LE_0RB1LA_1RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 69898242). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=265116163628239 ops=70276479 p=12 *)
Lemma bsim_074_01 : halts (TM_from_str "1RB1LF_1RC1LF_0RD0LD_1LE0RE_0LA1RG_0LA0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70276495). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=287027326511 ops=70360615 p=12 *)
Lemma bsim_074_02 : halts (TM_from_str "1RB1LA_0RC1RE_1LC1RD_0RG1LB_0RA1LF_0LA0LE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70360631). vm_cast_no_check (eq_refl (Some true)). Qed.
