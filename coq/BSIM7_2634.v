(* BSIM7_2634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44455419035 ops=33528148 p=12 *)
Lemma bsim_2634_00 : halts (TM_from_str "1RB0LE_1LC1RA_0RE0RD_0LF0LE_1LD1RC_1RA0LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33528164). vm_cast_no_check (eq_refl (Some true)). Qed.
