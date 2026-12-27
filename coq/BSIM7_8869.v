(* BSIM7_8869.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8869) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140665226776754 ops=40857192 p=7 *)
Lemma bsim_8869_00 : halts (TM_from_str "1RB0RC_1LC0RF_0RA0LD_0LE---_1RC0LC_0RG0RA_0LE1RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40857208). vm_cast_no_check (eq_refl (Some true)). Qed.
