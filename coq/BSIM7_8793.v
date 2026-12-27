(* BSIM7_8793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100986900741573 ops=40532060 p=10 *)
Lemma bsim_8793_00 : halts (TM_from_str "1RB---_0LC1LD_1LF1LA_0LC1LE_0LB1LG_1RG0RF_1LD0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40532076). vm_cast_no_check (eq_refl (Some true)). Qed.
