(* BSIM7_17325.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17325) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10886021890470 ops=21162797 p=7 *)
Lemma bsim_17325_00 : halts (TM_from_str "1RB0LA_1RC1LA_1RD0RF_1RE0RG_1LB0RC_1RC1RA_---0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21162813). vm_cast_no_check (eq_refl (Some true)). Qed.
