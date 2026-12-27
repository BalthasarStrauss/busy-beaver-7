(* BSIM7_5308.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5308) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=70706315654 ops=33909694 p=12 *)
Lemma bsim_5308_00 : ~ halts (TM_from_str "1RB0RC_1LC0RE_1RA1LD_0LC0RF_1RG0RB_0LA1LF_---1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 33909710). vm_cast_no_check (eq_refl (Some false)). Qed.
