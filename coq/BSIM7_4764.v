(* BSIM7_4764.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4764) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=34334885225 ops=22464758 p=12 *)
Lemma bsim_4764_00 : ~ halts (TM_from_str "1RB1RC_1LC1RA_1LG0LD_0LE0RF_1RE0RA_0LB1LD_---0RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 22464774). vm_cast_no_check (eq_refl (Some false)). Qed.
