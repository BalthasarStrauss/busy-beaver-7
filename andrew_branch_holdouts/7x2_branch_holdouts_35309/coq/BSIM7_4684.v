(* BSIM7_4684.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4684) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=3989518718 ops=55839980 p=12 *)
Lemma bsim_4684_00 : ~ halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1RB_1RA0RC_0RB0RD_0LA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 55839996). vm_cast_no_check (eq_refl (Some false)). Qed.
