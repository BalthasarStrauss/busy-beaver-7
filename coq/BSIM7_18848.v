(* BSIM7_18848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69646220481991 ops=25156839 p=12 *)
Lemma bsim_18848_00 : halts (TM_from_str "1RB0RB_0RC1LC_0LD0RG_1LE---_1RF0LE_1RA1RD_0RC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25156855). vm_cast_no_check (eq_refl (Some true)). Qed.
