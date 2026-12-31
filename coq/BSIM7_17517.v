(* BSIM7_17517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73145855463 ops=24682694 p=12 *)
Lemma bsim_17517_00 : halts (TM_from_str "1RB0LE_1RC0RD_0RD0RF_1LD1LA_0LA1LE_1RG0RB_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24682710). vm_cast_no_check (eq_refl (Some true)). Qed.
