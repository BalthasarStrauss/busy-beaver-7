(* BSIM7_8620.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111963454594779 ops=33391987 p=12 *)
Lemma bsim_8620_00 : halts (TM_from_str "1RB1LE_1RC0RD_1LD0LC_1RE1RD_1LA0LF_0LG0RA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33392003). vm_cast_no_check (eq_refl (Some true)). Qed.
