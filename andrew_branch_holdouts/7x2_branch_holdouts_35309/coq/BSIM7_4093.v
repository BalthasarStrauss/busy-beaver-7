(* BSIM7_4093.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4093) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102302634602438 ops=43472282 p=12 *)
Lemma bsim_4093_00 : halts (TM_from_str "1RB1RE_0LC0LG_1LE0RD_1LB1LE_1RF1LB_0RD0RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43472298). vm_cast_no_check (eq_refl (Some true)). Qed.
