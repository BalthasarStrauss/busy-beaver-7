(* BSIM7_7877.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7877) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12098985589 ops=647063553 p=6 *)
Lemma bsim_7877_00 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RE0RD_1RF0RB_1RA0RG_0LD1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 647063569). vm_cast_no_check (eq_refl (Some true)). Qed.
