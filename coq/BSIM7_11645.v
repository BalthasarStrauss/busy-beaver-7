(* BSIM7_11645.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11645) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=365723790890 ops=45968515 p=8 *)
Lemma bsim_11645_00 : halts (TM_from_str "1RB0LC_0RC0LF_1LD1LA_1RE1RG_1LB0RD_0LE1RC_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45968531). vm_cast_no_check (eq_refl (Some true)). Qed.
