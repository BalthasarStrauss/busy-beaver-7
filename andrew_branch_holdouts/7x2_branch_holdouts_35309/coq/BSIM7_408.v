(* BSIM7_408.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61088232599 ops=744157 p=10 *)
Lemma bsim_408_00 : halts (TM_from_str "1RB0RE_1LC1RB_---1LD_1LE0LG_1RA0LF_1LE0RB_0LA1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61088232598 ops=744157 p=10 *)
Lemma bsim_408_01 : halts (TM_from_str "1RB0RE_1LC1RB_---1LD_1LE0LG_1RA0LF_1LE0RC_0LA1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61088232598 ops=744157 p=10 *)
Lemma bsim_408_02 : halts (TM_from_str "1RB0RE_1LC1RB_---1LD_1LE0LG_1RA0LF_1LE1RC_0LA1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some true)). Qed.
