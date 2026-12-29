(* BSIM7_621.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 621) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153904117308 ops=1507560 p=12 *)
Lemma bsim_621_00 : halts (TM_from_str "1RB0LE_0LC1RF_1LF1RD_0RE0RA_1RC0LA_---0LG_1LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904117308 ops=1507560 p=12 *)
Lemma bsim_621_01 : halts (TM_from_str "1RB0LE_0LC1RG_1LF1RD_0RE0RA_1RC0LA_1LD0LF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904117310 ops=1507560 p=12 *)
Lemma bsim_621_02 : halts (TM_from_str "1RB0LE_0LC1RG_1LF1RD_0RE0RA_1RC0LA_1LD0LF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.
