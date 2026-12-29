(* BSIM7_12111.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71750618513 ops=23686620 p=12 *)
Lemma bsim_12111_00 : halts (TM_from_str "1RB1LA_0RC0LE_1LD1RG_0LA---_0RF1LF_1LC0LG_1RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23686636). vm_cast_no_check (eq_refl (Some true)). Qed.
