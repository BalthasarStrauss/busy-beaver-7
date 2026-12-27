(* BSIM7_3648.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3648) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50119799139 ops=40075286 p=12 *)
Lemma bsim_3648_00 : halts (TM_from_str "1RB---_0RC1RF_1RD0LE_1LC0LC_0RA0LG_0LC1RE_1LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40075302). vm_cast_no_check (eq_refl (Some true)). Qed.
