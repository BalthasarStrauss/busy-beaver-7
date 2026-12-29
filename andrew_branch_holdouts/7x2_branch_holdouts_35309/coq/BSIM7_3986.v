(* BSIM7_3986.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3986) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21919590797 ops=37384628 p=9 *)
Lemma bsim_3986_00 : halts (TM_from_str "1RB---_1RC0LF_0RD1LG_1RE0RB_1LB0RC_0LE1LA_0LG1LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 37384644). vm_cast_no_check (eq_refl (Some true)). Qed.
