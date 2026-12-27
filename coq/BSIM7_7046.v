(* BSIM7_7046.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7046) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=256892810261182 ops=34773187 p=12 *)
Lemma bsim_7046_00 : halts (TM_from_str "1RB0LE_1RC1LF_0RD0LF_1LD1RA_1RG0LB_1RG1RE_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34773203). vm_cast_no_check (eq_refl (Some true)). Qed.
