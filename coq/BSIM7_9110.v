(* BSIM7_9110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=194323960256542 ops=25767667 p=12 *)
Lemma bsim_9110_00 : halts (TM_from_str "1RB1LE_0RC1RA_0RD1RF_1RE0RA_0LA1RG_0RG---_1LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25767683). vm_cast_no_check (eq_refl (Some true)). Qed.
