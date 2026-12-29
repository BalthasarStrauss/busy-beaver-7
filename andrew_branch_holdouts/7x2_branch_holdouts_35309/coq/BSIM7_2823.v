(* BSIM7_2823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1472131298 ops=24461740 p=12 *)
Lemma bsim_2823_00 : ~ halts (TM_from_str "1RB0LA_0RC1RG_1RD0LD_1LA1RE_0RF1LD_0RC0RA_1RC---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 24461756). vm_cast_no_check (eq_refl (Some false)). Qed.
