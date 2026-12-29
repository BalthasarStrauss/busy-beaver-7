(* BSIM7_4823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1371536416 ops=36521231 p=10 *)
Lemma bsim_4823_00 : ~ halts (TM_from_str "1RB1LD_1LC0LC_1RA1LB_1RE0RA_1RF0RD_1LC1RG_---1LF") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 36521247). vm_cast_no_check (eq_refl (Some false)). Qed.
