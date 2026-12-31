(* BSIM7_17187.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29751883201499 ops=23993530 p=12 *)
Lemma bsim_17187_00 : halts (TM_from_str "1RB---_1RC1RF_1LD0RA_1LE0LE_1RF1LD_1LE1RG_1RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23993546). vm_cast_no_check (eq_refl (Some true)). Qed.
