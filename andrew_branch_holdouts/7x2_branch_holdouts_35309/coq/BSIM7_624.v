(* BSIM7_624.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153903316532 ops=1507560 p=12 *)
Lemma bsim_624_00 : halts (TM_from_str "1RB1RC_0LC1RF_1LF1RD_1RE0RA_1LD0LC_---0LG_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902675924 ops=1507560 p=12 *)
Lemma bsim_624_01 : halts (TM_from_str "1RB1RC_0LC1RF_1LF1RD_1RE0RA_1LD1RE_---0LG_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123123582116 ops=1507560 p=12 *)
Lemma bsim_624_02 : halts (TM_from_str "1RB1RC_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0LA0LF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.
