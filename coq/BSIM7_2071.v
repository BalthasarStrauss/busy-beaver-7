(* BSIM7_2071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39834883905895 ops=29630819 p=12 *)
Lemma bsim_2071_00 : halts (TM_from_str "1RB0LD_0LC0RB_1RA1LC_---1LE_0LF1LC_0LG1RC_1RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29630835). vm_cast_no_check (eq_refl (Some true)). Qed.
