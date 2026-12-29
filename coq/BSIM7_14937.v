(* BSIM7_14937.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14937) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2772070979167 ops=21141839 p=7 *)
Lemma bsim_14937_00 : halts (TM_from_str "1RB1LE_1LC1RF_1RD0LD_1RC0LE_0LC1LA_1RG0RB_1RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21141855). vm_cast_no_check (eq_refl (Some true)). Qed.
