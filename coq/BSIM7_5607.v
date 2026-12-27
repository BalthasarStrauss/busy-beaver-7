(* BSIM7_5607.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5607) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148409599173744 ops=30693367 p=8 *)
Lemma bsim_5607_00 : halts (TM_from_str "1RB0RA_0RC1RG_1LD0LC_1LE1RA_---0LF_1RB0LF_1RF1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30693383). vm_cast_no_check (eq_refl (Some true)). Qed.
