(* BSIM7_14521.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14521) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737714859558 ops=23837838 p=8 *)
Lemma bsim_14521_00 : halts (TM_from_str "1RB1RG_0LC1RE_1RD0RC_0LE1RA_1RC0LF_1LD0RF_0RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23837854). vm_cast_no_check (eq_refl (Some true)). Qed.
