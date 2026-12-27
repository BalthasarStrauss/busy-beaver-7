(* BSIM7_9792.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9792) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737672914911 ops=42922043 p=8 *)
Lemma bsim_9792_00 : halts (TM_from_str "1RB1LG_1LB1RC_0RD0RB_1LE0RA_1LF---_0LA1LF_1RD0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42922059). vm_cast_no_check (eq_refl (Some true)). Qed.
