(* BSIM7_048.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 48) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153906519710 ops=1507574 p=12 *)
Lemma bsim_048_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0LB0RG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905398593 ops=1507574 p=12 *)
Lemma bsim_048_01 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA0RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905398616 ops=1507574 p=12 *)
Lemma bsim_048_02 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA0RG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.
