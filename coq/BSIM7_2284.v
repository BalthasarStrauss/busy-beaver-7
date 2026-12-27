(* BSIM7_2284.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2284) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38089720752867 ops=31924833 p=12 *)
Lemma bsim_2284_00 : halts (TM_from_str "1RB0LG_1LC1RF_0LE1LD_1LC0LB_1LA0LA_0RB0RF_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31924849). vm_cast_no_check (eq_refl (Some true)). Qed.
