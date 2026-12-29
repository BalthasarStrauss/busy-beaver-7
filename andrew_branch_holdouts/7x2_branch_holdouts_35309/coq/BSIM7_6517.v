(* BSIM7_6517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=624659124857 ops=152822139 p=6 *)
Lemma bsim_6517_00 : halts (TM_from_str "1RB1RD_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB0RG_0RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 152822155). vm_cast_no_check (eq_refl (Some true)). Qed.
