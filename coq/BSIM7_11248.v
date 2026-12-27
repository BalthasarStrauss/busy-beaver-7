(* BSIM7_11248.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11248) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30126866846 ops=46709808 p=4 *)
Lemma bsim_11248_00 : halts (TM_from_str "1RB0LC_1LA0RF_1RD0LD_0RE0RG_1LB0LF_1RC1RA_0RE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 46709824). vm_cast_no_check (eq_refl (Some true)). Qed.
