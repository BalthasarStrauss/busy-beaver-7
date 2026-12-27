(* BSIM7_4108.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4108) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74726442033 ops=32425483 p=12 *)
Lemma bsim_4108_00 : halts (TM_from_str "1RB1LA_1LC1RD_---0RB_1RE1RG_1LF0LB_0LE0LA_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32425499). vm_cast_no_check (eq_refl (Some true)). Qed.
