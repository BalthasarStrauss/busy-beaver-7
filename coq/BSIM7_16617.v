(* BSIM7_16617.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86512600370 ops=22478878 p=12 *)
Lemma bsim_16617_00 : halts (TM_from_str "1RB0RE_1LC1RD_0RA0RD_0LG1LE_1RF0LG_---1LG_1RC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22478894). vm_cast_no_check (eq_refl (Some true)). Qed.
