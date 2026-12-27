(* BSIM7_3233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187184398033 ops=27461134 p=9 *)
Lemma bsim_3233_00 : halts (TM_from_str "1RB1RA_0LC1RC_0LE0RD_1LB1RE_1LA0RF_1LD1RG_---1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27461150). vm_cast_no_check (eq_refl (Some true)). Qed.
