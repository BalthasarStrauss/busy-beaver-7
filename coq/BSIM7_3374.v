(* BSIM7_3374.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38307961989574 ops=38610619 p=9 *)
Lemma bsim_3374_00 : halts (TM_from_str "1RB0RG_1RC1RF_1LD---_1LA1LE_1LB0LD_0RA1RA_1LA0LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 38610635). vm_cast_no_check (eq_refl (Some true)). Qed.
