(* BSIM7_12885.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12885) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=92987661192 ops=35241535 p=12 *)
Lemma bsim_12885_00 : ~ halts (TM_from_str "1RB1RF_1LC1LC_0LD1LB_1RE1RD_1RA0LB_1RF0RG_---0RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 35241551). vm_cast_no_check (eq_refl (Some false)). Qed.
