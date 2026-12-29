(* BSIM7_15140.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15140) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23072129170597 ops=23817847 p=12 *)
Lemma bsim_15140_00 : halts (TM_from_str "1RB0RC_1LC1LA_1RD0LC_0RE0RF_0LE1LC_1RG1RE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23817863). vm_cast_no_check (eq_refl (Some true)). Qed.
