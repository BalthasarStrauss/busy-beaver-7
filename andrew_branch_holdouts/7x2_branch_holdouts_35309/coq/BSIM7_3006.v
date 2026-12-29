(* BSIM7_3006.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3006) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36149504407 ops=26166416 p=12 *)
Lemma bsim_3006_00 : halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1LD_0LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
