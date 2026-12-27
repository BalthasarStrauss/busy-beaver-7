(* BSIM7_10782.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10782) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=57226955562 ops=45256311 p=9 *)
Lemma bsim_10782_00 : ~ halts (TM_from_str "1RB0LC_1LA0RD_1RD0LD_1RE1LA_1RB1RF_0RG1RA_0LC---") c0.
Proof. apply (accel_nonhalts _ 9 (N.to_nat 200000) 45256327). vm_cast_no_check (eq_refl (Some false)). Qed.
