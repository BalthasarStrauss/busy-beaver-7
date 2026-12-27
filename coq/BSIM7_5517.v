(* BSIM7_5517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39654692887443 ops=35423098 p=8 *)
Lemma bsim_5517_00 : halts (TM_from_str "1RB1RD_0RC0RB_1LD0RF_0RE---_0RA0LF_1LG0LE_1RA0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35423114). vm_cast_no_check (eq_refl (Some true)). Qed.
