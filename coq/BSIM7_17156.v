(* BSIM7_17156.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17156) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23072118033237 ops=23817847 p=12 *)
Lemma bsim_17156_00 : halts (TM_from_str "1RB0RC_1LC0RE_1RD0LC_0RE0RF_0LE1LC_1RG1LD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23817863). vm_cast_no_check (eq_refl (Some true)). Qed.
