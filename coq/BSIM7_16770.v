(* BSIM7_16770.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16770) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89846940624912 ops=23006123 p=12 *)
Lemma bsim_16770_00 : halts (TM_from_str "1RB0RA_1LC0LF_1LG0RD_0LB0LE_0RF---_1LD0RC_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23006139). vm_cast_no_check (eq_refl (Some true)). Qed.
