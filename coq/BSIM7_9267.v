(* BSIM7_9267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97238389734 ops=41564568 p=12 *)
Lemma bsim_9267_00 : halts (TM_from_str "1RB0RE_1LC1RA_0RD1LB_1LB1RD_1RF1RC_1LG0LC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41564584). vm_cast_no_check (eq_refl (Some true)). Qed.
