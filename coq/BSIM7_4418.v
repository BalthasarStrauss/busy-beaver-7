(* BSIM7_4418.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4418) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11778160541285 ops=22619003 p=12 *)
Lemma bsim_4418_00 : halts (TM_from_str "1RB1LG_1LC0RE_1LD1LB_1LA1LG_0RB0RF_1RC1RE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22619019). vm_cast_no_check (eq_refl (Some true)). Qed.
