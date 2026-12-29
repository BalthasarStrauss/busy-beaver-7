(* BSIM7_4867.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4867) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158280588449 ops=65000952 p=12 *)
Lemma bsim_4867_00 : halts (TM_from_str "1RB0LB_0LC0LF_0LG1RD_1LE0RC_1LA1LD_1RC1RA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65000968). vm_cast_no_check (eq_refl (Some true)). Qed.
