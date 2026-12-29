(* BSIM7_3297.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3297) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586130667335 ops=29422097 p=12 *)
Lemma bsim_3297_00 : halts (TM_from_str "1RB0LG_1RC1LB_1LB0LD_1LA1LE_1RF1LC_0RD0RF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29422113). vm_cast_no_check (eq_refl (Some true)). Qed.
