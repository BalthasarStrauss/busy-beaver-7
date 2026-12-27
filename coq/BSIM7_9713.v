(* BSIM7_9713.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9713) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2934722446148 ops=39291272 p=12 *)
Lemma bsim_9713_00 : halts (TM_from_str "1RB1RD_1RC0RD_0LA0RB_1LE1LF_0LF0LC_1RA0LG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39291288). vm_cast_no_check (eq_refl (Some true)). Qed.
