(* BSIM7_4919.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68693874710 ops=26842273 p=12 *)
Lemma bsim_4919_00 : halts (TM_from_str "1RB0LC_1RC1LG_1LA1RD_1RE1RD_---1RF_0RB1RB_1LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26842289). vm_cast_no_check (eq_refl (Some true)). Qed.
