(* BSIM7_1739.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1739) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47518922970931 ops=25637539 p=12 *)
Lemma bsim_1739_00 : halts (TM_from_str "1RB1LG_1RC0RB_1LD0RB_1RC0LE_0LA0RF_0LC---_1LD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25637555). vm_cast_no_check (eq_refl (Some true)). Qed.
