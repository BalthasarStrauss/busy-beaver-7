(* BSIM7_7713.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7713) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21337046170161 ops=28717540 p=12 *)
Lemma bsim_7713_00 : halts (TM_from_str "1RB1LB_0LC0LB_1LA1LD_1RE1RG_1RC0RF_1RD0RD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28717556). vm_cast_no_check (eq_refl (Some true)). Qed.
