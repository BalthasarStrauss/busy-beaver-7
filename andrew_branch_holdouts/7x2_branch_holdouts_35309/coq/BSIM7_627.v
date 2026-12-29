(* BSIM7_627.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153903316534 ops=1507560 p=12 *)
Lemma bsim_627_00 : halts (TM_from_str "1RB1RC_0LC1RG_1LF1RD_1RE0RA_1LD0LC_0LA0LF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903316536 ops=1507560 p=12 *)
Lemma bsim_627_01 : halts (TM_from_str "1RB1RC_0LC1RG_1LF1RD_1RE0RA_1LD0LC_0LA0LF_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902675924 ops=1507560 p=12 *)
Lemma bsim_627_02 : halts (TM_from_str "1RB1RC_0LC1RG_1LF1RD_1RE0RA_1LD1RE_0LA0LF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.
