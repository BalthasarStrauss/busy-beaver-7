(* BSIM7_16301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39931911617 ops=21212404 p=12 *)
Lemma bsim_16301_00 : halts (TM_from_str "1RB1LE_1RC---_1RD1RF_0LA1RC_0LF0LC_0RC1LG_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212420). vm_cast_no_check (eq_refl (Some true)). Qed.
