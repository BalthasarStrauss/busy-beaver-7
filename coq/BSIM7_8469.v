(* BSIM7_8469.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108859789012 ops=40009790 p=12 *)
Lemma bsim_8469_00 : halts (TM_from_str "1RB1RD_1LC1RG_0RA1LB_0RG1LE_1RC1LF_0LE1RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40009806). vm_cast_no_check (eq_refl (Some true)). Qed.
