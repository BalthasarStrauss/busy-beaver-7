(* BSIM7_15641.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72085805852432 ops=26987862 p=12 *)
Lemma bsim_15641_00 : halts (TM_from_str "1RB0RF_1LC0RE_1LA0LD_0LB0LG_1RB1RF_0RC0RF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26987878). vm_cast_no_check (eq_refl (Some true)). Qed.
