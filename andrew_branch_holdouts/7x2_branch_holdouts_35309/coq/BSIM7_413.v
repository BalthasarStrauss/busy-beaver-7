(* BSIM7_413.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61088232598 ops=744158 p=10 *)
Lemma bsim_413_00 : halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0LG_------") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744174). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61088232598 ops=744158 p=10 *)
Lemma bsim_413_01 : halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1LG_------") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744174). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61088582244 ops=744158 p=10 *)
Lemma bsim_413_02 : halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE1RF_1RA0LD_0LF1LG_---0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744174). vm_cast_no_check (eq_refl (Some true)). Qed.
