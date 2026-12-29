(* BSIM7_668.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902195462 ops=1507562 p=12 *)
Lemma bsim_668_00 : halts (TM_from_str "1RB1RE_1RC0RG_1LD1RC_1RC0RA_1LF1RD_0LA0LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=215463906382 ops=1507562 p=12 *)
Lemma bsim_668_01 : halts (TM_from_str "1RB1RE_1RC1RG_1LD0LE_0LG0RA_1LF1RD_0LA0LF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184683371224 ops=1507562 p=12 *)
Lemma bsim_668_02 : halts (TM_from_str "1RB1RE_1RC1RG_1LD0LE_0LG0RA_1LF1RD_0LA0LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
