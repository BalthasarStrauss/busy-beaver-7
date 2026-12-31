(* BSIM7_15604.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15604) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98547240770140 ops=26784476 p=12 *)
Lemma bsim_15604_00 : halts (TM_from_str "1RB0RE_1LC1LA_1RE0LD_1LC0LF_1RA1RC_0LG1LC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26784492). vm_cast_no_check (eq_refl (Some true)). Qed.
