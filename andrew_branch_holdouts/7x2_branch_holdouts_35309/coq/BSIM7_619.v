(* BSIM7_619.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 619) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123122461034 ops=1507560 p=12 *)
Lemma bsim_619_00 : halts (TM_from_str "1RB---_0RC1RF_1RD0LA_1LE1RG_0LF0LE_1RG1RD_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122461034 ops=1507560 p=12 *)
Lemma bsim_619_01 : halts (TM_from_str "1RB---_0RC1RF_1RD0LF_1LE1RG_0LF0LE_1RG1RD_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996222 ops=1507560 p=12 *)
Lemma bsim_619_02 : halts (TM_from_str "1RB0LC_0RC1RE_1RD0LA_1LE1RG_---0LF_1LG0LF_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.
