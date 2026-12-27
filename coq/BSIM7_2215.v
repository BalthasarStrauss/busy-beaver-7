(* BSIM7_2215.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2215) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=92112591652 ops=31202877 p=12 *)
Lemma bsim_2215_00 : ~ halts (TM_from_str "1RB1RC_0LC0LE_0RA1LD_1LB0LA_1LG0LF_1RF1RA_---1LD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 31202893). vm_cast_no_check (eq_refl (Some false)). Qed.
