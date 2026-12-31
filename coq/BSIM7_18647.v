(* BSIM7_18647.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10752933990561 ops=24166257 p=12 *)
Lemma bsim_18647_00 : halts (TM_from_str "1RB0RF_1RC1LC_1LD0RC_1RF1LE_1RA0LE_0RG1RE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24166273). vm_cast_no_check (eq_refl (Some true)). Qed.
