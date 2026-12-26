(* BSIM7_1653.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1653) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32399158816407 ops=22835689 p=12 *)
Lemma bsim_1653_00 : halts (TM_from_str "1RB1RA_1RC1RB_0LD0RG_1LF1RE_0LF0RB_1LA1LC_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22835705). vm_cast_no_check (eq_refl (Some true)). Qed.
