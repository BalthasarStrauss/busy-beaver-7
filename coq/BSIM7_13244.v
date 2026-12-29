(* BSIM7_13244.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=330197700624647 ops=37839018 p=12 *)
Lemma bsim_13244_00 : halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC0RA_1LG0LF_1LG1RG_1RC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37839034). vm_cast_no_check (eq_refl (Some true)). Qed.
