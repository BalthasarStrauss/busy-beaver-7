(* BSIM7_11985.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11985) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=34836084270144 ops=26385121 p=10 *)
Lemma bsim_11985_00 : ~ halts (TM_from_str "1RB1RF_1LC1LE_0RD0LC_1RB1RA_---1LF_1LB0RG_0RG1RD") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 26385137). vm_cast_no_check (eq_refl (Some false)). Qed.
