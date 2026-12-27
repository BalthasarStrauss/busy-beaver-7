(* BSIM7_4746.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142216091519985 ops=20306528 p=12 *)
Lemma bsim_4746_00 : halts (TM_from_str "1RB0LF_0RC1RD_0LD1RC_1LE0RG_0RF0LE_1LG1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
