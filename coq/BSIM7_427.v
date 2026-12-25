(* BSIM7_427.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 427) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103079216984 ops=24341732 p=12 *)
Lemma bsim_427_00 : halts (TM_from_str "1RB1LE_1LC1RC_1RD0RB_0RE0RG_1RF1LA_0LA1LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24341748). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41285634407637 ops=28246426 p=10 *)
Lemma bsim_427_01 : halts (TM_from_str "1RB1LF_1RC1RG_0RD1RE_1RE0RB_1LA0RF_0LC0LA_---1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28246442). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=87485108271 ops=31954662 p=12 *)
Lemma bsim_427_02 : halts (TM_from_str "1RB1RF_1RC1RA_1LD1LE_0RB1LC_0LC1RF_---0RG_0LD1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31954678). vm_cast_no_check (eq_refl (Some true)). Qed.
