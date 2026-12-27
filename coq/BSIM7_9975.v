(* BSIM7_9975.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9975) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142233632080 ops=43659992 p=12 *)
Lemma bsim_9975_00 : halts (TM_from_str "1RB---_0RC1RC_1LD0RD_1LE0LF_1RF1LC_0LC0LG_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43660008). vm_cast_no_check (eq_refl (Some true)). Qed.
