(* BSIM7_11072.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11072) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=259743024775 ops=28772701 p=12 *)
Lemma bsim_11072_00 : halts (TM_from_str "1RB---_0RC1RD_1LA0LF_1LE1RB_0RD1LF_1LG0LE_0LC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28772717). vm_cast_no_check (eq_refl (Some true)). Qed.
