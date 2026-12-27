(* BSIM7_6767.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6767) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1584619980091 ops=35147720 p=12 *)
Lemma bsim_6767_00 : halts (TM_from_str "1RB---_1LC1LD_0RD0RB_0LE1RF_1LC1LG_1RB0RC_1LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35147736). vm_cast_no_check (eq_refl (Some true)). Qed.
