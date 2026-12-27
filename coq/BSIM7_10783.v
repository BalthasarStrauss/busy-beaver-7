(* BSIM7_10783.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10783) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=42963685512 ops=45256311 p=9 *)
Lemma bsim_10783_00 : ~ halts (TM_from_str "1RB0LC_1LA0RG_1RD0LG_1RE---_1RB1RF_1RD1RA_1RA1LA") c0.
Proof. apply (accel_nonhalts _ 9 (N.to_nat 200000) 45256327). vm_cast_no_check (eq_refl (Some false)). Qed.
