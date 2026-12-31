(* BSIM7_17575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81679463333280 ops=24804958 p=8 *)
Lemma bsim_17575_00 : halts (TM_from_str "1RB---_1LC0RB_0RD0LB_1RF1LE_0LC1LB_0RG0RE_0LG0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24804974). vm_cast_no_check (eq_refl (Some true)). Qed.
