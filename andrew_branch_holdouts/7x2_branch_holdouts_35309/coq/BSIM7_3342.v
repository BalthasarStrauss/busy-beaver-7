(* BSIM7_3342.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3342) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36432120533 ops=29874250 p=12 *)
Lemma bsim_3342_00 : halts (TM_from_str "1RB1LA_1LC0RG_0RF1LD_0LE0LA_1RF0LB_1RA---_0RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29874266). vm_cast_no_check (eq_refl (Some true)). Qed.
