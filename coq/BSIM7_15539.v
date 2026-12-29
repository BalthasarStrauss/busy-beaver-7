(* BSIM7_15539.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28093485960120 ops=26748195 p=12 *)
Lemma bsim_15539_00 : halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB0LG_0RA0RE_0RD0RE_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26748211). vm_cast_no_check (eq_refl (Some true)). Qed.
