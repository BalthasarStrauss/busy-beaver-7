(* BSIM7_14919.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891133746986 ops=26154522 p=12 *)
Lemma bsim_14919_00 : halts (TM_from_str "1RB0RG_0RC1LC_1LD0RG_1LE---_1RE0LF_0LB1LA_1RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26154538). vm_cast_no_check (eq_refl (Some true)). Qed.
