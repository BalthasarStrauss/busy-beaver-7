(* BSIM7_9338.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9338) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113012641068 ops=41905103 p=12 *)
Lemma bsim_9338_00 : halts (TM_from_str "1RB0RF_0LC1RA_1RF1LD_1LE1LB_1LA1LG_0RA1RC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41905119). vm_cast_no_check (eq_refl (Some true)). Qed.
