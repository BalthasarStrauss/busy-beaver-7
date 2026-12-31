(* BSIM7_18722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=512632392088 ops=24460213 p=8 *)
Lemma bsim_18722_00 : halts (TM_from_str "1RB---_1LC0RG_0RF1LD_0LE1LE_1LB0LA_1LG0LF_1RB0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24460229). vm_cast_no_check (eq_refl (Some true)). Qed.
