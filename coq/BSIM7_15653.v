(* BSIM7_15653.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15653) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22796531277487 ops=27053810 p=12 *)
Lemma bsim_15653_00 : halts (TM_from_str "1RB0RF_0RC0RD_1RD0LE_1LC0RA_1LC0LE_1RE0RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27053826). vm_cast_no_check (eq_refl (Some true)). Qed.
