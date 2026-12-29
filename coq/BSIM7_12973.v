(* BSIM7_12973.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12973) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=5908428467232 ops=22994645 p=12 *)
Lemma bsim_12973_00 : ~ halts (TM_from_str "1RB1RA_1RC0LB_1RD0RA_1RE1LB_1LD0RF_---0RG_1RG1LC") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 22994661). vm_cast_no_check (eq_refl (Some false)). Qed.
