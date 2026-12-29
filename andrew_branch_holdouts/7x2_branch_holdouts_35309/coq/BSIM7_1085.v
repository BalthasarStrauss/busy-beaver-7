(* BSIM7_1085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179015396974 ops=2184751 p=12 *)
Lemma bsim_1085_00 : halts (TM_from_str "1RB1RA_1RC1RG_0LD1LC_1RG1LE_1LC0LF_1LA---_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2184767). vm_cast_no_check (eq_refl (Some true)). Qed.
