(* BSIM7_11130.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11130) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148063646984298 ops=37117001 p=8 *)
Lemma bsim_11130_00 : halts (TM_from_str "1RB1RB_0RC---_1LD0LE_1RE0LC_1RA0RF_1RG0RD_0LD1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37117017). vm_cast_no_check (eq_refl (Some true)). Qed.
