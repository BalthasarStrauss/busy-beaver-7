(* BSIM7_9868.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9868) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54277433360445 ops=43198964 p=4 *)
Lemma bsim_9868_00 : halts (TM_from_str "1RB1LF_1RC0LF_1RD0RA_1RE0RF_1LA---_1RB0LG_1RA1LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 43198980). vm_cast_no_check (eq_refl (Some true)). Qed.
