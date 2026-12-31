(* BSIM7_18198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12222198102398 ops=21912967 p=12 *)
Lemma bsim_18198_00 : halts (TM_from_str "1RB0RB_1LC0LE_1LA1LD_1LB1LG_1LD1RF_0RE0RF_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21912983). vm_cast_no_check (eq_refl (Some true)). Qed.
