(* BSIM7_630.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123122461034 ops=1507560 p=12 *)
Lemma bsim_630_00 : halts (TM_from_str "1RB1RD_0RC1RG_1RD0LA_1LE1RF_0LA0LE_0RC0RA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184682570470 ops=1507560 p=12 *)
Lemma bsim_630_01 : halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_1LC0RA_1LF1RD_---0LG_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902675924 ops=1507560 p=12 *)
Lemma bsim_630_02 : halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_1RC0RA_1LF1RD_---0LG_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.
