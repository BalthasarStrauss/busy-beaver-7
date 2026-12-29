(* BSIM7_3598.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43789835499 ops=31304675 p=12 *)
Lemma bsim_3598_00 : halts (TM_from_str "1RB1RC_1LC1RD_0RA1LB_---1LE_1RG0LF_1LE1RC_0LB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304691). vm_cast_no_check (eq_refl (Some true)). Qed.
