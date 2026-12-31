(* BSIM7_15747.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15747) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=251337681757287 ops=27338993 p=12 *)
Lemma bsim_15747_00 : halts (TM_from_str "1RB1RF_1RC0RC_0RD1RA_1LE1LB_0LA0LE_1RG---_1RD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27339009). vm_cast_no_check (eq_refl (Some true)). Qed.
