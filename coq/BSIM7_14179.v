(* BSIM7_14179.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14179) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=39501156187606 ops=24286715 p=10 *)
Lemma bsim_14179_00 : ~ halts (TM_from_str "1RB1RC_1LC1RG_1RD0LB_---0RE_0LE0LF_1LB0RA_0LE1RF") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 24286731). vm_cast_no_check (eq_refl (Some false)). Qed.
