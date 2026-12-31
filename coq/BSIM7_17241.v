(* BSIM7_17241.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61898461894771 ops=22912675 p=12 *)
Lemma bsim_17241_00 : halts (TM_from_str "1RB0RA_0RC1RC_0LD1RE_1LE---_0LA1LF_0LG1LG_1LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22912691). vm_cast_no_check (eq_refl (Some true)). Qed.
