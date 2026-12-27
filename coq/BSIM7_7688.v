(* BSIM7_7688.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7688) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42125727625598 ops=27988776 p=12 *)
Lemma bsim_7688_00 : halts (TM_from_str "1RB1RG_1LC1LB_0RD0LB_1RF0LE_1RE0RC_1RA0LB_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27988792). vm_cast_no_check (eq_refl (Some true)). Qed.
