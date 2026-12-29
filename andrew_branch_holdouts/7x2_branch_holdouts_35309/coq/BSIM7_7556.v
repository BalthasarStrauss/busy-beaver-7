(* BSIM7_7556.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7556) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10069888715612464 ops=385773980 p=12 *)
Lemma bsim_7556_00 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0LC1LG_1RA1LB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385773996). vm_cast_no_check (eq_refl (Some true)). Qed.
