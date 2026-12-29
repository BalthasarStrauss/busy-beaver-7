(* BSIM7_12195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100861098475556 ops=36179579 p=12 *)
Lemma bsim_12195_00 : halts (TM_from_str "1RB1RD_0RC0RB_0LD1LA_1RE1LG_1LF0LC_1RE0RG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36179595). vm_cast_no_check (eq_refl (Some true)). Qed.
