(* BSIM7_5123.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5123) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=154440905588 ops=76746429 p=12 *)
Lemma bsim_5123_00 : halts (TM_from_str "1RB1LE_0RC0RF_1LD0RF_1LE---_0LA0LB_1RG1RG_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 76746445). vm_cast_no_check (eq_refl (Some true)). Qed.
