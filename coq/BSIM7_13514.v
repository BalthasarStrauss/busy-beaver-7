(* BSIM7_13514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67019868725213 ops=24201485 p=12 *)
Lemma bsim_13514_00 : halts (TM_from_str "1RB0LB_1RC0LF_0RD1RE_1LB---_1LB0RA_0RA1LG_1RE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24201501). vm_cast_no_check (eq_refl (Some true)). Qed.
