(* BSIM7_1465.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1465) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=223949972347008 ops=23731417 p=8 *)
Lemma bsim_1465_00 : halts (TM_from_str "1RB0RF_1RC0LD_1LD1RA_0LG1LE_1RG1LB_1LF1RA_---1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23731433). vm_cast_no_check (eq_refl (Some true)). Qed.
