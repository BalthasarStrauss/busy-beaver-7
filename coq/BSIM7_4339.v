(* BSIM7_4339.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4339) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=313731267776 ops=29912498 p=10 *)
Lemma bsim_4339_00 : halts (TM_from_str "1RB0RD_1LC---_1LF1RA_0LE1RD_1RF0RF_1RC0LG_0LF0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29912514). vm_cast_no_check (eq_refl (Some true)). Qed.
