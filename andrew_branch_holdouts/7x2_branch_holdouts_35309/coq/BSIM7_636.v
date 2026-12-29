(* BSIM7_636.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902195446 ops=1507560 p=12 *)
Lemma bsim_636_00 : halts (TM_from_str "1RB1RE_1RC1RG_1LD1RC_1RC0RA_1LF1RD_0LA0LF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902195448 ops=1507560 p=12 *)
Lemma bsim_636_01 : halts (TM_from_str "1RB1RE_1RC1RG_1LD1RC_1RC0RA_1LF1RD_0LA0LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902195450 ops=1507560 p=12 *)
Lemma bsim_636_02 : halts (TM_from_str "1RB1RE_1RC1RG_1LD1RC_1RC0RA_1LF1RD_0LA0LF_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.
