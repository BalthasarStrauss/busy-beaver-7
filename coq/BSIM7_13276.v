(* BSIM7_13276.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13276) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81163687596 ops=41057882 p=9 *)
Lemma bsim_13276_00 : halts (TM_from_str "1RB0RB_1LC0LC_1RD1LC_1RE0RE_1LF1RA_0LG1LB_---1LF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 41057898). vm_cast_no_check (eq_refl (Some true)). Qed.
