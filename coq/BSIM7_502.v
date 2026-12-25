(* BSIM7_502.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 502) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56840894100 ops=22012336 p=12 *)
Lemma bsim_502_00 : halts (TM_from_str "1RB1LF_1RC0RA_0RD0LG_0RE0LA_1LF---_1LG0RB_1LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22012352). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=56840899608 ops=22012336 p=12 *)
Lemma bsim_502_01 : halts (TM_from_str "1RB1LF_1RC0RA_0RD0LG_1RE0LA_1LB---_1LG0RB_1LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22012352). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=86585714828 ops=22138138 p=12 *)
Lemma bsim_502_02 : halts (TM_from_str "1RB0RG_1RC0LF_1LD1LC_1RF0LE_1LD1LD_---1RA_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22138154). vm_cast_no_check (eq_refl (Some true)). Qed.
