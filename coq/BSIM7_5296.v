(* BSIM7_5296.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5296) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=126168291012 ops=33488964 p=12 *)
Lemma bsim_5296_00 : halts (TM_from_str "1RB1RD_1LC1LE_1RA1LB_1RE0LB_1LA1RF_1RG0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33488980). vm_cast_no_check (eq_refl (Some true)). Qed.
