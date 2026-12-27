(* BSIM7_9980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43923325790772 ops=43705221 p=12 *)
Lemma bsim_9980_00 : halts (TM_from_str "1RB---_0RC1RF_1LD1RB_0LE0RF_1RA0LC_0RG1LC_0LC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43705237). vm_cast_no_check (eq_refl (Some true)). Qed.
