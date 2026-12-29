(* BSIM7_12050.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12050) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=299708321171250 ops=34773187 p=12 *)
Lemma bsim_12050_00 : halts (TM_from_str "1RB0LE_1RC1LD_0LD1RG_1RG1RE_0RF0LB_1LF1RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34773203). vm_cast_no_check (eq_refl (Some true)). Qed.
