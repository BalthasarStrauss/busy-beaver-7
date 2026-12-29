(* BSIM7_14242.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14242) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29354486886434 ops=21969025 p=12 *)
Lemma bsim_14242_00 : halts (TM_from_str "1RB0RB_1RC1RD_1LD0RA_1RA0LE_0LF0LC_0LG1LB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21969041). vm_cast_no_check (eq_refl (Some true)). Qed.
