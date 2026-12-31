(* BSIM7_17277.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=197028544966476 ops=24228640 p=12 *)
Lemma bsim_17277_00 : halts (TM_from_str "1RB0LE_1RC1LD_0RD0RG_1LE1RF_1LB1LB_---0RA_0RA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24228656). vm_cast_no_check (eq_refl (Some true)). Qed.
