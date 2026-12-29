(* BSIM7_2436.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2436) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=1101017940 ops=16261685 p=12 *)
Lemma bsim_2436_00 : ~ halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_0RF1RC_1LD1RG_0RB---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 16261701). vm_cast_no_check (eq_refl (Some false)). Qed.
