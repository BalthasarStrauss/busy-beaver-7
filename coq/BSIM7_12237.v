(* BSIM7_12237.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90131585463653 ops=39894140 p=10 *)
Lemma bsim_12237_00 : halts (TM_from_str "1RB---_1RC0RC_1RD0RG_0RE1RD_1LF1RA_1LC0LF_1LC0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39894156). vm_cast_no_check (eq_refl (Some true)). Qed.
