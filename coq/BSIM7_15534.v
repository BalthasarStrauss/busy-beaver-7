(* BSIM7_15534.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15534) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35354330598234 ops=26710547 p=12 *)
Lemma bsim_15534_00 : halts (TM_from_str "1RB1LB_1LC0LB_0RD1LA_1RE1LE_1RF0RG_1LA0RD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26710563). vm_cast_no_check (eq_refl (Some true)). Qed.
