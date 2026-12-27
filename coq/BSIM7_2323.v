(* BSIM7_2323.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2323) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74726442030 ops=32425225 p=12 *)
Lemma bsim_2323_00 : halts (TM_from_str "1RB0RB_1RC1RG_1LD0LF_---0LE_1RF1LE_1LD1RB_0RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32425241). vm_cast_no_check (eq_refl (Some true)). Qed.
