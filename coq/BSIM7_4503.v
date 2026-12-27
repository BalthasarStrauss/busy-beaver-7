(* BSIM7_4503.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49638849979331 ops=34729927 p=12 *)
Lemma bsim_4503_00 : halts (TM_from_str "1RB0RC_1RC1RG_0RD0LD_1LE1RB_1LF0LE_0RD0RC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34729943). vm_cast_no_check (eq_refl (Some true)). Qed.
