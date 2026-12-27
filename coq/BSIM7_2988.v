(* BSIM7_2988.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2988) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72247356094 ops=28120833 p=12 *)
Lemma bsim_2988_00 : halts (TM_from_str "1RB0LF_1RC1RC_1LD0RA_1LA0LE_---1LC_0LG1LB_1RG0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28120849). vm_cast_no_check (eq_refl (Some true)). Qed.
