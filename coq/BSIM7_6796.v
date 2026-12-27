(* BSIM7_6796.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18051127260848 ops=21150333 p=12 *)
Lemma bsim_6796_00 : halts (TM_from_str "1RB0RC_1LC1RG_0RB1LD_0LE1LB_0RF0LB_1RA---_0RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21150349). vm_cast_no_check (eq_refl (Some true)). Qed.
