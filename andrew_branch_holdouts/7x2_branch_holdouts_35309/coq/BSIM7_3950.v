(* BSIM7_3950.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3950) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117671238512694 ops=36179579 p=12 *)
Lemma bsim_3950_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1RE0LG_1RF1LE_1RG0LC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36179595). vm_cast_no_check (eq_refl (Some true)). Qed.
