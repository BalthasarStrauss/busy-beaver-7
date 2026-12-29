(* BSIM7_4957.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4957) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=254504524146820 ops=69720568 p=12 *)
Lemma bsim_4957_00 : halts (TM_from_str "1RB---_0RC1RA_1RD1RB_0RE0LE_1LF1RC_1LG0LF_1RD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 69720584). vm_cast_no_check (eq_refl (Some true)). Qed.
