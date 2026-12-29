(* BSIM7_14661.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29327908576763 ops=20811623 p=12 *)
Lemma bsim_14661_00 : halts (TM_from_str "1RB1LG_1LC1RF_0LD1LB_0RE0LE_1LA1LC_1LB0RF_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20811639). vm_cast_no_check (eq_refl (Some true)). Qed.
