(* BSIM7_8666.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8666) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=233296613214712 ops=40330897 p=12 *)
Lemma bsim_8666_00 : halts (TM_from_str "1RB---_1LC0LA_0LE1RD_0RB0RD_1LF0LE_0RB1LG_0LE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40330913). vm_cast_no_check (eq_refl (Some true)). Qed.
