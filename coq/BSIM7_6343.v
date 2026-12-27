(* BSIM7_6343.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6343) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32779868599 ops=33571348 p=10 *)
Lemma bsim_6343_00 : halts (TM_from_str "1RB0LG_1RC0LB_1RD0RF_0LE0RB_0LA1LE_0RC0RD_---1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33571364). vm_cast_no_check (eq_refl (Some true)). Qed.
