(* BSIM7_15862.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15862) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117634878259453 ops=22307463 p=12 *)
Lemma bsim_15862_00 : halts (TM_from_str "1RB0RD_1RC1LF_1LD0RB_1RA1LE_1RE0LB_0LC1LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22307479). vm_cast_no_check (eq_refl (Some true)). Qed.
