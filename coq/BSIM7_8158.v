(* BSIM7_8158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75282628095759 ops=37235499 p=12 *)
Lemma bsim_8158_00 : halts (TM_from_str "1RB1RG_0RC0RB_0RD1LF_1LD1RE_---0LC_1LA1LF_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37235515). vm_cast_no_check (eq_refl (Some true)). Qed.
