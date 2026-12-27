(* BSIM7_2179.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2179) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38311933812525 ops=30718689 p=12 *)
Lemma bsim_2179_00 : halts (TM_from_str "1RB1LA_0LC1RC_0RA1LD_0LE0RB_1LF0LC_0LG0LA_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718705). vm_cast_no_check (eq_refl (Some true)). Qed.
