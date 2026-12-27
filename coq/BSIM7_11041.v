(* BSIM7_11041.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11041) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46878873396636 ops=23604631 p=8 *)
Lemma bsim_11041_00 : halts (TM_from_str "1RB0RA_0LC1RE_0LD1LC_1LA0LF_1RA1RC_1LG1LB_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23604647). vm_cast_no_check (eq_refl (Some true)). Qed.
