(* BSIM7_6367.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6367) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31714800074449 ops=38094689 p=12 *)
Lemma bsim_6367_00 : halts (TM_from_str "1RB0RE_1LC0RC_1RD1LC_---1RA_1RF1LF_0LG0RA_1RF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38094705). vm_cast_no_check (eq_refl (Some true)). Qed.
