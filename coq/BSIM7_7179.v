(* BSIM7_7179.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7179) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63852597217231 ops=31969035 p=12 *)
Lemma bsim_7179_00 : halts (TM_from_str "1RB---_1LC1LB_1LD0LB_0RE0LF_1RG0RD_1RF0RC_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31969051). vm_cast_no_check (eq_refl (Some true)). Qed.
