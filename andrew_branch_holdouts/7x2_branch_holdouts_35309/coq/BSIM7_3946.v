(* BSIM7_3946.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100861061047626 ops=36179579 p=12 *)
Lemma bsim_3946_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE0LG_1RF1LE_1RE0LC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36179595). vm_cast_no_check (eq_refl (Some true)). Qed.
