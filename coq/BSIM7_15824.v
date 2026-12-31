(* BSIM7_15824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86368333425584 ops=27491636 p=12 *)
Lemma bsim_15824_00 : halts (TM_from_str "1RB1RF_1LC1RG_1RD1LB_1LF0RE_0RC1RE_---0LG_0RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27491652). vm_cast_no_check (eq_refl (Some true)). Qed.
