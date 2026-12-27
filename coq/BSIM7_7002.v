(* BSIM7_7002.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7002) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35498886529761 ops=30092709 p=12 *)
Lemma bsim_7002_00 : halts (TM_from_str "1RB0RG_1RC1RB_1LD0RA_0RD0LE_1LB1LF_0LD0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30092725). vm_cast_no_check (eq_refl (Some true)). Qed.
