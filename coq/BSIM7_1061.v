(* BSIM7_1061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=308890377652 ops=96772596 p=12 *)
Lemma bsim_1061_00 : halts (TM_from_str "1RB1RD_1LC1LF_1RF0RA_1LE1LG_0RB1LD_0LB1RC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96772612). vm_cast_no_check (eq_refl (Some true)). Qed.
