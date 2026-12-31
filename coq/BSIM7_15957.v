(* BSIM7_15957.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15957) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52833742011 ops=20667856 p=12 *)
Lemma bsim_15957_00 : halts (TM_from_str "1RB1LB_1LC0LD_---1LA_1LG1LE_1LF1RG_0RG1LB_1RE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20667872). vm_cast_no_check (eq_refl (Some true)). Qed.
