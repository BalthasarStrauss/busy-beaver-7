(* BSIM7_18427.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18427) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=21449405834 ops=22086757 p=12 *)
Lemma bsim_18427_00 : ~ halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_1RE1RF_0LG0RB_---1RG_1RD0RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 22086773). vm_cast_no_check (eq_refl (Some false)). Qed.
