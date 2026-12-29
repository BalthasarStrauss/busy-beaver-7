(* BSIM7_7531.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7531) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14097845357133595 ops=378946206 p=12 *)
Lemma bsim_7531_00 : halts (TM_from_str "1RB1RF_1RC0RA_1RD0LG_1LE0LB_1LA0LE_0RG1RC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 378946222). vm_cast_no_check (eq_refl (Some true)). Qed.
