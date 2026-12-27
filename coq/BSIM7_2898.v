(* BSIM7_2898.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62147443792427 ops=36371798 p=12 *)
Lemma bsim_2898_00 : halts (TM_from_str "1RB0LB_1RC---_1LD1LE_1LB1LC_1LF0LE_1RG0LA_0RG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36371814). vm_cast_no_check (eq_refl (Some true)). Qed.
