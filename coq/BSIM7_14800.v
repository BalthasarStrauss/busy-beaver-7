(* BSIM7_14800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31021269037 ops=25772289 p=8 *)
Lemma bsim_14800_00 : halts (TM_from_str "1RB0RC_0LC0LE_1RD1LB_0RA0RB_0LB1LF_1LG---_0LC0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25772305). vm_cast_no_check (eq_refl (Some true)). Qed.
