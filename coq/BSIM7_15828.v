(* BSIM7_15828.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15828) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891234719164 ops=27535058 p=12 *)
Lemma bsim_15828_00 : halts (TM_from_str "1RB1LA_0RC1LC_1LD0RG_1LE---_1RE0LF_0LB1LA_1RG1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27535074). vm_cast_no_check (eq_refl (Some true)). Qed.
