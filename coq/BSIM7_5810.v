(* BSIM7_5810.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38364002709267 ops=30739553 p=12 *)
Lemma bsim_5810_00 : halts (TM_from_str "1RB---_1RC1LD_1LD0RF_0LG0LE_1RF1LA_1RG0RF_1LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30739569). vm_cast_no_check (eq_refl (Some true)). Qed.
