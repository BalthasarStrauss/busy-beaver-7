(* BSIM7_10372.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10372) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65987535604493 ops=44211318 p=12 *)
Lemma bsim_10372_00 : halts (TM_from_str "1RB0LE_0LC1RD_1RF1LA_1LA---_1LC0LC_1RB1RG_0RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44211334). vm_cast_no_check (eq_refl (Some true)). Qed.
