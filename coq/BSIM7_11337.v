(* BSIM7_11337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=352203093780393 ops=46909957 p=9 *)
Lemma bsim_11337_00 : halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_1LB0LE_1LG0LF_0RD1LD_---1RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46909973). vm_cast_no_check (eq_refl (Some true)). Qed.
