(* BSIM7_1528.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1528) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=971496516 ops=2768152 p=8 *)
Lemma bsim_1528_00 : ~ halts (TM_from_str "1RB---_1RC0RA_0RD0LF_1RE0RG_1RF0RB_1LC0LF_1LD1LF") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 2768168). vm_cast_no_check (eq_refl (Some false)). Qed.
