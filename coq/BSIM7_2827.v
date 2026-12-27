(* BSIM7_2827.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10306502388818 ops=35429289 p=6 *)
Lemma bsim_2827_00 : halts (TM_from_str "1RB---_0RC1LE_1LD1RF_0LE0RC_1RB0LB_0RD0RG_0LE1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 35429305). vm_cast_no_check (eq_refl (Some true)). Qed.
