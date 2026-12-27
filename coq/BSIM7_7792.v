(* BSIM7_7792.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7792) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145709741658 ops=30695605 p=12 *)
Lemma bsim_7792_00 : halts (TM_from_str "1RB0LF_0LC0LE_1RD0RB_0RE---_1RF0RG_1LA0LF_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30695621). vm_cast_no_check (eq_refl (Some true)). Qed.
