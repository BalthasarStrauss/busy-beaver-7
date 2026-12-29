(* BSIM7_2184.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2184) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11091587860 ops=10079519 p=6 *)
Lemma bsim_2184_00 : halts (TM_from_str "1RB1RD_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB0RG_0RC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 10079535). vm_cast_no_check (eq_refl (Some true)). Qed.
