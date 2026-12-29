(* BSIM7_15187.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91750639140833 ops=26262943 p=10 *)
Lemma bsim_15187_00 : halts (TM_from_str "1RB1LD_1RC1LA_1RD0RG_1RE0LD_1LA0RF_0RB1RB_---0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26262959). vm_cast_no_check (eq_refl (Some true)). Qed.
