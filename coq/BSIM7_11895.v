(* BSIM7_11895.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11895) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23409540705 ops=33145094 p=4 *)
Lemma bsim_11895_00 : halts (TM_from_str "1RB1LE_1RC0RB_0LD1RF_0LA0LE_1LB1LD_1LA1RG_---0RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 33145110). vm_cast_no_check (eq_refl (Some true)). Qed.
