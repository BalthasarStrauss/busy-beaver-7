(* BSIM7_17237.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13354301245770 ops=22437796 p=6 *)
Lemma bsim_17237_00 : halts (TM_from_str "1RB0RG_0LC0LD_1RE1LA_1LD1LB_0RF0RA_0RD0RC_---1RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22437812). vm_cast_no_check (eq_refl (Some true)). Qed.
