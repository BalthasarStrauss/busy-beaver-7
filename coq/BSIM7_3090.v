(* BSIM7_3090.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3090) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159909773936602 ops=36975959 p=12 *)
Lemma bsim_3090_00 : halts (TM_from_str "1RB1RG_1LC1RF_0LD0LC_1RE1RB_0RA---_0RC1LD_0LG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36975975). vm_cast_no_check (eq_refl (Some true)). Qed.
