(* BSIM7_2775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171097835142 ops=34116549 p=12 *)
Lemma bsim_2775_00 : halts (TM_from_str "1RB---_0LC0RG_1LE1RD_1RE0LB_1LF1LC_1LA0LE_1RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34116565). vm_cast_no_check (eq_refl (Some true)). Qed.
