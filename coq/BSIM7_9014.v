(* BSIM7_9014.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9014) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140404852446 ops=41360802 p=12 *)
Lemma bsim_9014_00 : halts (TM_from_str "1RB0RD_0RC1RE_0LD1RA_1LE1LC_0RG1LF_1LA0LB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41360818). vm_cast_no_check (eq_refl (Some true)). Qed.
