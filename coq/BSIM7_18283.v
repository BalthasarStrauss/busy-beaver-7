(* BSIM7_18283.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18283) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30130358691135 ops=22248369 p=12 *)
Lemma bsim_18283_00 : halts (TM_from_str "1RB0LC_0RC1LE_0LD1RD_1LA0LB_1RB0RF_1LC1RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22248385). vm_cast_no_check (eq_refl (Some true)). Qed.
