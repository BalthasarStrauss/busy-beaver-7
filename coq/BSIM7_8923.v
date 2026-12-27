(* BSIM7_8923.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138068846882 ops=41077558 p=6 *)
Lemma bsim_8923_00 : halts (TM_from_str "1RB---_1RC0RG_1RD0RF_1LE1RC_1LB0LE_1RB0RA_0RB0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41077574). vm_cast_no_check (eq_refl (Some true)). Qed.
