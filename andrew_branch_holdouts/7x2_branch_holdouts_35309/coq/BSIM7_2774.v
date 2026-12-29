(* BSIM7_2774.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1869397770 ops=23029977 p=11 *)
Lemma bsim_2774_00 : ~ halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RB_1RF1LC_0LD0RE_1RD---") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 23029993). vm_cast_no_check (eq_refl (Some false)). Qed.
