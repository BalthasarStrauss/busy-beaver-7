(* BSIM7_2589.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2589) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=910017790 ops=18001461 p=11 *)
Lemma bsim_2589_00 : ~ halts (TM_from_str "1RB0RB_1LC0RD_1RE0LD_0RE1RF_0LB0RA_0LC1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 18001477). vm_cast_no_check (eq_refl (Some false)). Qed.
