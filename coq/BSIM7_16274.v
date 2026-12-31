(* BSIM7_16274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115306209837 ops=20327137 p=12 *)
Lemma bsim_16274_00 : halts (TM_from_str "1RB0LF_1LC0RD_0LD1LB_0RA0LE_1RD1LF_0RG---_0RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20327153). vm_cast_no_check (eq_refl (Some true)). Qed.
