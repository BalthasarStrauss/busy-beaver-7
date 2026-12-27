(* BSIM7_3589.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3589) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92255449943625 ops=37534913 p=7 *)
Lemma bsim_3589_00 : halts (TM_from_str "1RB1LC_0LC1RB_1LA0LD_1RC1LE_---0LF_0RB0RG_1RF1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37534929). vm_cast_no_check (eq_refl (Some true)). Qed.
