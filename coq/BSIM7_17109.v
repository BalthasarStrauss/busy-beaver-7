(* BSIM7_17109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4385028002576 ops=23683635 p=12 *)
Lemma bsim_17109_00 : halts (TM_from_str "1RB0RF_1LC0RA_---1LD_1LE1LG_1LF0LE_1RB0LD_1LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23683651). vm_cast_no_check (eq_refl (Some true)). Qed.
