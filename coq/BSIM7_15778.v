(* BSIM7_15778.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15778) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20846155483560 ops=22018201 p=10 *)
Lemma bsim_15778_00 : halts (TM_from_str "1RB---_1RC1RB_1LD1RE_1RG0LE_0RD0LF_1RD0LB_1LB0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22018217). vm_cast_no_check (eq_refl (Some true)). Qed.
