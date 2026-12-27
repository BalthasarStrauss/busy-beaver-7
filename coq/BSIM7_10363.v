(* BSIM7_10363.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=249360723092 ops=44147612 p=12 *)
Lemma bsim_10363_00 : halts (TM_from_str "1RB0LF_1LC1RB_0RA1LD_1RE0LE_0LG0LA_1RC0RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44147628). vm_cast_no_check (eq_refl (Some true)). Qed.
