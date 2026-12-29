(* BSIM7_2404.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16204827388 ops=16011402 p=12 *)
Lemma bsim_2404_00 : halts (TM_from_str "1RB1LF_1RC0RA_1LD0RF_---1LE_1LA0LB_0LA1RG_1RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 16011418). vm_cast_no_check (eq_refl (Some true)). Qed.
