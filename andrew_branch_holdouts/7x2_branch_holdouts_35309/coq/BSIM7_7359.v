(* BSIM7_7359.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7359) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3182575787808367 ops=283715633 p=12 *)
Lemma bsim_7359_00 : halts (TM_from_str "1RB1RE_1LC0RC_1RE0LD_1LB0LF_0RE0RA_1RB1LG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 283715649). vm_cast_no_check (eq_refl (Some true)). Qed.
