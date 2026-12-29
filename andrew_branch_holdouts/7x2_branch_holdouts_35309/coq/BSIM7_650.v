(* BSIM7_650.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 650) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184683050966 ops=1507562 p=12 *)
Lemma bsim_650_00 : halts (TM_from_str "1RB1RC_0LC0RG_1LF1RD_1LE0RA_1LD1RE_0LA0LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903316554 ops=1507562 p=12 *)
Lemma bsim_650_01 : halts (TM_from_str "1RB1RC_0LC0RG_1LF1RD_1RE0RA_1LD0LC_0LA0LF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902675942 ops=1507562 p=12 *)
Lemma bsim_650_02 : halts (TM_from_str "1RB1RC_0LC0RG_1LF1RD_1RE0RA_1LD1RE_0LA0LF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
