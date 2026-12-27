(* BSIM7_6567.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84173561198 ops=31002279 p=12 *)
Lemma bsim_6567_00 : halts (TM_from_str "1RB0RF_1RC1RC_0RD1LE_0LE1RA_1LC1LD_0RG1RC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31002295). vm_cast_no_check (eq_refl (Some true)). Qed.
