(* BSIM7_11502.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11502) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26697655132 ops=21943191 p=12 *)
Lemma bsim_11502_00 : halts (TM_from_str "1RB0LB_1RC0RE_1RD0RF_1LA0LA_1LD1RE_1RA0RG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21943207). vm_cast_no_check (eq_refl (Some true)). Qed.
