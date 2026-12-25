(* BSIM7_254.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3339632417510 ops=88420143 p=12 *)
Lemma bsim_254_00 : halts (TM_from_str "1RB0RG_0RC0RD_1LD0RA_0LE0LF_1RG0LF_1LD0RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 88420159). vm_cast_no_check (eq_refl (Some true)). Qed.
