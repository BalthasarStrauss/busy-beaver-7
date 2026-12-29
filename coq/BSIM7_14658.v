(* BSIM7_14658.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14658) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5217329109273 ops=20462777 p=12 *)
Lemma bsim_14658_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RB1LC_0RF0RG_---0RA_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20462793). vm_cast_no_check (eq_refl (Some true)). Qed.
