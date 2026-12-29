(* BSIM7_11725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41426567103 ops=23770867 p=12 *)
Lemma bsim_11725_00 : halts (TM_from_str "1RB1LA_1RC1RE_0RD1RB_1LE0LB_0LA0RF_1RG0RD_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23770883). vm_cast_no_check (eq_refl (Some true)). Qed.
