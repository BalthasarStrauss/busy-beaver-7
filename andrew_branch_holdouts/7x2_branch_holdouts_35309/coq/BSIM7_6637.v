(* BSIM7_6637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=722918516052195 ops=159047247 p=12 *)
Lemma bsim_6637_00 : halts (TM_from_str "1RB---_1RC1LE_1LD0RD_1RF1LB_1LB0LE_1RC0RG_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 159047263). vm_cast_no_check (eq_refl (Some true)). Qed.
