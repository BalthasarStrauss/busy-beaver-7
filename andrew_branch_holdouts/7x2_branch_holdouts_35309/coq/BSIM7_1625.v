(* BSIM7_1625.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=561856320922 ops=3785347 p=12 *)
Lemma bsim_1625_00 : halts (TM_from_str "1RB0RG_1LC1LB_1RD0LB_1RG1RE_0LF0RC_---1RC_0RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3785363). vm_cast_no_check (eq_refl (Some true)). Qed.
