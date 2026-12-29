(* BSIM7_7360.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7360) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3182575787808315 ops=283715633 p=12 *)
Lemma bsim_7360_00 : halts (TM_from_str "1RB1RE_1LC0RC_1RE0LD_1LB1LF_0RE0RA_0LD0LG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 283715649). vm_cast_no_check (eq_refl (Some true)). Qed.
