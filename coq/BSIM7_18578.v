(* BSIM7_18578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8702647275495 ops=23630825 p=8 *)
Lemma bsim_18578_00 : halts (TM_from_str "1RB0LE_0RC1LA_1RD0LA_1LB1RF_0RB1LE_1RG0RD_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23630841). vm_cast_no_check (eq_refl (Some true)). Qed.
