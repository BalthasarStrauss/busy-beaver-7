(* BSIM7_6820.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6820) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23072118211215 ops=23817847 p=12 *)
Lemma bsim_6820_00 : halts (TM_from_str "1RB0RE_1LC0RD_1RG1RD_0LD1LE_1RF0LE_0RD0RC_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23817863). vm_cast_no_check (eq_refl (Some true)). Qed.
