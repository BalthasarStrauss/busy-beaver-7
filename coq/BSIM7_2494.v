(* BSIM7_2494.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18326001234686 ops=34370238 p=12 *)
Lemma bsim_2494_00 : halts (TM_from_str "1RB0LC_0LA---_0LD1LB_1RE0RD_1LF1LC_1RG0LE_0RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34370254). vm_cast_no_check (eq_refl (Some true)). Qed.
