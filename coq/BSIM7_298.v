(* BSIM7_298.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 298) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69141470353 ops=25640213 p=10 *)
Lemma bsim_298_00 : halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LA1RC_0RD0LF_0LG---_0LD1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25640229). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54220971660 ops=26166416 p=12 *)
Lemma bsim_298_01 : halts (TM_from_str "1RB0LE_1RC1RA_1LD1LE_0LF1LC_0RF1RD_1RG1LA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10145655687739 ops=28609530 p=12 *)
Lemma bsim_298_02 : halts (TM_from_str "1RB0RE_1LC0LF_1LA0RD_1RC0RD_1LD0LB_1LG0RF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28609546). vm_cast_no_check (eq_refl (Some true)). Qed.
