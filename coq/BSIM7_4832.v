(* BSIM7_4832.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29787404485598 ops=30092134 p=8 *)
Lemma bsim_4832_00 : halts (TM_from_str "1RB0RG_0RC---_1LD1RA_0LD0LE_0LF1LE_1RF0RC_0LF1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30092150). vm_cast_no_check (eq_refl (Some true)). Qed.
