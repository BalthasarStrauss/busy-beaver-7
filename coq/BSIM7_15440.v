(* BSIM7_15440.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15440) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=290820970251558 ops=26509849 p=12 *)
Lemma bsim_15440_00 : halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD0LE_1LF0LG_1RA1LD_1RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26509865). vm_cast_no_check (eq_refl (Some true)). Qed.
