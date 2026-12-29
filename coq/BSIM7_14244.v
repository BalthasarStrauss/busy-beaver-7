(* BSIM7_14244.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12594367955764 ops=22153603 p=12 *)
Lemma bsim_14244_00 : halts (TM_from_str "1RB1RA_0RC0LF_1LD0RD_1RE---_1LA1LF_0LA0LG_0RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22153619). vm_cast_no_check (eq_refl (Some true)). Qed.
