(* BSIM7_15509.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15509) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54673244338 ops=26605946 p=6 *)
Lemma bsim_15509_00 : halts (TM_from_str "1RB---_1LC0RC_1RE0LD_0LB0LG_0RB0LF_0LF1RA_0RC1LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26605962). vm_cast_no_check (eq_refl (Some true)). Qed.
