(* BSIM7_17846.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17846) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19546952609710 ops=24932067 p=12 *)
Lemma bsim_17846_00 : halts (TM_from_str "1RB0LG_0LC1LA_1LD1RC_1RE1LB_1RF0RE_0LD0RE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24932083). vm_cast_no_check (eq_refl (Some true)). Qed.
