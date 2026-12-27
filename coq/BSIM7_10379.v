(* BSIM7_10379.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10379) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69396026132287 ops=44245431 p=12 *)
Lemma bsim_10379_00 : halts (TM_from_str "1RB1RG_0RC1RA_1LD1RC_1LE0LF_1RE0LD_1RF0LB_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44245447). vm_cast_no_check (eq_refl (Some true)). Qed.
