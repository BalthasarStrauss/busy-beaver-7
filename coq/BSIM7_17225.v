(* BSIM7_17225.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17225) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39921231355 ops=21212404 p=12 *)
Lemma bsim_17225_00 : halts (TM_from_str "1RB1LE_1RC---_1RD1RF_0LA1RC_0LF0LC_0RC1LG_1LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212420). vm_cast_no_check (eq_refl (Some true)). Qed.
