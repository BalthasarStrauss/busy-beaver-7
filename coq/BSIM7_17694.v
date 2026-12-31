(* BSIM7_17694.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17694) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=25475845137 ops=1657160 p=12 *)
Lemma bsim_17694_00 : ~ halts (TM_from_str "1RB1RG_0LC0RF_1RF1LD_0LE---_1LB1LC_0RA1LF_0RB1RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 1657176). vm_cast_no_check (eq_refl (Some false)). Qed.
