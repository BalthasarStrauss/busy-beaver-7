(* BSIM7_6904.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6904) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=274912120220 ops=34145650 p=12 *)
Lemma bsim_6904_00 : ~ halts (TM_from_str "1RB1RG_0LC0RA_1RE0LD_1RA1LC_1LF1RC_1RB1LF_---0RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 34145666). vm_cast_no_check (eq_refl (Some false)). Qed.
