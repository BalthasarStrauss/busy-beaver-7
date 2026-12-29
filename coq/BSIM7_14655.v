(* BSIM7_14655.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57922693972846 ops=20063480 p=12 *)
Lemma bsim_14655_00 : halts (TM_from_str "1RB0RG_1RC0LB_1LD0LE_1RF1LB_1RA0RC_0RE0RD_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20063496). vm_cast_no_check (eq_refl (Some true)). Qed.
