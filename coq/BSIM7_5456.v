(* BSIM7_5456.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8902630690109 ops=34308356 p=12 *)
Lemma bsim_5456_00 : halts (TM_from_str "1RB0RF_1LC1LB_1RA1RD_0RG0LE_1RC1LB_---0RD_0LC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34308372). vm_cast_no_check (eq_refl (Some true)). Qed.
