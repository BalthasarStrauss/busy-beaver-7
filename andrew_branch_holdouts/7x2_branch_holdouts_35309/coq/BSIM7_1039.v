(* BSIM7_1039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=855646304 ops=2140448 p=6 *)
Lemma bsim_1039_00 : ~ halts (TM_from_str "1RB---_1LC0RG_1RE0RD_0RB1LE_1RF0LE_1LD1RC_0LF1RA") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 2140464). vm_cast_no_check (eq_refl (Some false)). Qed.
