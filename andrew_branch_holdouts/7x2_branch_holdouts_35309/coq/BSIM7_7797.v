(* BSIM7_7797.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7797) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8769599808133726 ops=477105662 p=12 *)
Lemma bsim_7797_00 : halts (TM_from_str "1RB0LG_1LC1RF_1RE0LD_1LC0LD_---0RF_0RA0RG_1RF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477105678). vm_cast_no_check (eq_refl (Some true)). Qed.
