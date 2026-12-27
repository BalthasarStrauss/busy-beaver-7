(* BSIM7_3005.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3005) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76777947960108 ops=29946952 p=12 *)
Lemma bsim_3005_00 : halts (TM_from_str "1RB0LE_1RC0RF_1LD---_1LB0RA_1LA1LE_1LF1RG_1LD1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29946968). vm_cast_no_check (eq_refl (Some true)). Qed.
