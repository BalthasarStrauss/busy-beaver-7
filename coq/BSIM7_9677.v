(* BSIM7_9677.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9677) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=420440570616 ops=32050227 p=12 *)
Lemma bsim_9677_00 : halts (TM_from_str "1RB1RD_1LC0RD_1RD0LD_1RE0LE_0LF0RA_---1LG_0RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32050243). vm_cast_no_check (eq_refl (Some true)). Qed.
