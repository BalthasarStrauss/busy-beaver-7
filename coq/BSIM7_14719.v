(* BSIM7_14719.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14719) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87289436048 ops=25685774 p=12 *)
Lemma bsim_14719_00 : halts (TM_from_str "1RB1RG_1LC0LF_---1LD_1LE1RE_1RF1LB_1LD1RG_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25685790). vm_cast_no_check (eq_refl (Some true)). Qed.
