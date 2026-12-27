(* BSIM7_2641.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=193907385822588 ops=34423369 p=12 *)
Lemma bsim_2641_00 : halts (TM_from_str "1RB0LC_1LC0RE_1LD0RC_0LE0LG_1LF1LA_1RC0RF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34423385). vm_cast_no_check (eq_refl (Some true)). Qed.
