(* BSIM7_623.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 623) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184682730617 ops=1507560 p=12 *)
Lemma bsim_623_00 : halts (TM_from_str "1RB0RG_1LC0RA_0LD0RD_1RF1LE_1RC0LE_1LE1RB_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123123582116 ops=1507560 p=12 *)
Lemma bsim_623_01 : halts (TM_from_str "1RB1RC_0LC1RF_1LF1RD_0RE0RA_1RC0LA_---0LG_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184683050948 ops=1507560 p=12 *)
Lemma bsim_623_02 : halts (TM_from_str "1RB1RC_0LC1RF_1LF1RD_1LE0RA_1LD1RE_---0LG_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.
