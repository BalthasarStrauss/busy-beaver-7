(* BSIM7_13868.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13868) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115307162133 ops=20327137 p=12 *)
Lemma bsim_13868_00 : halts (TM_from_str "1RB0LB_1LC0RD_0LD1LB_0RE0LG_0LF0RG_0RA---_1RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20327153). vm_cast_no_check (eq_refl (Some true)). Qed.
