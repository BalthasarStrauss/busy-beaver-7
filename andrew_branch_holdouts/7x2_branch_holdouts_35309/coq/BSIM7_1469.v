(* BSIM7_1469.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=294138769700 ops=2639804 p=12 *)
Lemma bsim_1469_00 : halts (TM_from_str "1RB0LF_0LC1RE_1LD1RC_0RB0LD_0RA0RF_1RG---_0LB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2639820). vm_cast_no_check (eq_refl (Some true)). Qed.
