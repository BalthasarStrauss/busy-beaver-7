(* BSIM7_16195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=23999983827 ops=20782014 p=12 *)
Lemma bsim_16195_00 : ~ halts (TM_from_str "1RB1LG_1LC---_1RE1LD_0LC1RE_1RF0RC_1LA1RE_1LG1LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 20782030). vm_cast_no_check (eq_refl (Some false)). Qed.
