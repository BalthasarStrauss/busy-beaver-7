(* BSIM7_4029.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4029) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=3215363798 ops=40329518 p=12 *)
Lemma bsim_4029_00 : ~ halts (TM_from_str "1RB1RG_1RC0RF_1LD1RE_1LB0LD_1RA0RC_0RD1LD_0LA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 40329534). vm_cast_no_check (eq_refl (Some false)). Qed.
