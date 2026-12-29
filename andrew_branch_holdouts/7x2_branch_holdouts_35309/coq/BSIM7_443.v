(* BSIM7_443.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51527501618 ops=807212 p=12 *)
Lemma bsim_443_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RE1LF_---0RA_0LA0LG_0LF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807228). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527501618 ops=807212 p=12 *)
Lemma bsim_443_01 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RE1LF_---0RA_0LA0LG_0LF1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807228). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527501618 ops=807212 p=12 *)
Lemma bsim_443_02 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RE1LF_---0RA_0LA0LG_0LF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807228). vm_cast_no_check (eq_refl (Some true)). Qed.
