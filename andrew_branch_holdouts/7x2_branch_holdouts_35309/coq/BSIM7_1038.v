(* BSIM7_1038.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1038) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=855646334 ops=2139664 p=6 *)
Lemma bsim_1038_00 : ~ halts (TM_from_str "1RB0LA_1LC1RD_0RE1LA_1RA0RC_1LD0RF_0LB1RG_1RE---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 2139680). vm_cast_no_check (eq_refl (Some false)). Qed.
