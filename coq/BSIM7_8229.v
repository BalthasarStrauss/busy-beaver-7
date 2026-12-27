(* BSIM7_8229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58916815742 ops=38523034 p=12 *)
Lemma bsim_8229_00 : halts (TM_from_str "1RB0RG_1RC0LE_1LD1RB_1LF1LB_0RC1LE_1RA0LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38523050). vm_cast_no_check (eq_refl (Some true)). Qed.
