(* BSIM7_9220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45892149593 ops=41433595 p=7 *)
Lemma bsim_9220_00 : halts (TM_from_str "1RB0RA_1RC1LA_1RD1RG_0RE0LD_1LF1RF_1LD1RB_---1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 41433611). vm_cast_no_check (eq_refl (Some true)). Qed.
