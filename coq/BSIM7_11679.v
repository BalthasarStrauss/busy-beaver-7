(* BSIM7_11679.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11679) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58372784782 ops=20552569 p=12 *)
Lemma bsim_11679_00 : halts (TM_from_str "1RB1LF_0RC1LF_1LD0RG_1LE---_1RC0RA_0LB1RE_1RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20552585). vm_cast_no_check (eq_refl (Some true)). Qed.
