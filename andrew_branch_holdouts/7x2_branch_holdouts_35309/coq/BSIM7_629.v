(* BSIM7_629.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123122461030 ops=1507560 p=12 *)
Lemma bsim_629_00 : halts (TM_from_str "1RB1RD_0RC1RE_1RD0LA_1LE1RG_---0LF_0LA0LF_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122461030 ops=1507560 p=12 *)
Lemma bsim_629_01 : halts (TM_from_str "1RB1RD_0RC1RG_1RD0LA_1LE1RF_0LA0LE_0RC0RA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122461032 ops=1507560 p=12 *)
Lemma bsim_629_02 : halts (TM_from_str "1RB1RD_0RC1RG_1RD0LA_1LE1RF_0LA0LE_0RC0RA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.
