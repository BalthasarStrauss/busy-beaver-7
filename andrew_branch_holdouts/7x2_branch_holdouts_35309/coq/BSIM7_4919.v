(* BSIM7_4919.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=527517672508482 ops=68567794 p=12 *)
Lemma bsim_4919_00 : halts (TM_from_str "1RB1RC_1LA0RA_1RG1RD_1RE0LG_1LF0LB_1LA0LF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68567810). vm_cast_no_check (eq_refl (Some true)). Qed.
