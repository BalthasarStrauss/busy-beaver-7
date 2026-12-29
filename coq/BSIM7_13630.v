(* BSIM7_13630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39177865396 ops=22278042 p=12 *)
Lemma bsim_13630_00 : halts (TM_from_str "1RB1RA_1LC1RE_1LD1LB_1RA1LG_---0RF_1LC1RC_0LC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22278058). vm_cast_no_check (eq_refl (Some true)). Qed.
