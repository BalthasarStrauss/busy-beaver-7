(* BSIM7_8070.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8070) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=60055945190 ops=31315433 p=10 *)
Lemma bsim_8070_00 : ~ halts (TM_from_str "1RB---_0RC1RG_1LD0RG_0LE0LD_1LB0RF_1RF1RC_1RA0LE") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 31315449). vm_cast_no_check (eq_refl (Some false)). Qed.
