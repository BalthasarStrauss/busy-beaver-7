(* BSIM7_2166.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2166) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10030185801 ops=9809834 p=12 *)
Lemma bsim_2166_00 : halts (TM_from_str "1RB0RC_1LC1RG_0LE1RD_1LF1LE_1RF0LB_1RA---_0RB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 9809850). vm_cast_no_check (eq_refl (Some true)). Qed.
