(* BSIM7_10058.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10058) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=24002615395 ops=20782014 p=12 *)
Lemma bsim_10058_00 : ~ halts (TM_from_str "1RB1LB_0LC1RD_1RD1LB_1RE0RC_0LF1RA_---0RG_1LG1LE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 20782030). vm_cast_no_check (eq_refl (Some false)). Qed.
