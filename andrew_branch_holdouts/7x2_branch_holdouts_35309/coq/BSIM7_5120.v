(* BSIM7_5120.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5120) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=154469203799 ops=76746429 p=12 *)
Lemma bsim_5120_00 : halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LA0LB_---0RB_1RG1RG_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 76746445). vm_cast_no_check (eq_refl (Some true)). Qed.
