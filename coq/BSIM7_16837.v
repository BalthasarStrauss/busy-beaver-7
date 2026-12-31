(* BSIM7_16837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72215485119233 ops=23089357 p=8 *)
Lemma bsim_16837_00 : halts (TM_from_str "1RB---_1RC0LB_1LD1RF_0RB0LE_1RB0LD_0RC0RG_1RD1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23089373). vm_cast_no_check (eq_refl (Some true)). Qed.
