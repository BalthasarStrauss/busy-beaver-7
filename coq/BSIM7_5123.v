(* BSIM7_5123.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5123) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71176537817614 ops=24991025 p=12 *)
Lemma bsim_5123_00 : halts (TM_from_str "1RB0RF_0RC1LE_1RD1RA_0LE---_0RA0LF_1LG0RB_0LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24991041). vm_cast_no_check (eq_refl (Some true)). Qed.
