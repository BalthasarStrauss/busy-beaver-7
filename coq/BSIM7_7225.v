(* BSIM7_7225.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7225) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=32219077651 ops=21360301 p=12 *)
Lemma bsim_7225_00 : ~ halts (TM_from_str "1RB0RE_0LC1RF_1RD1LB_1RA0LG_0RC1RE_---1LD_0LA1LG") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 21360317). vm_cast_no_check (eq_refl (Some false)). Qed.
