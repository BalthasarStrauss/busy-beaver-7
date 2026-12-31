(* BSIM7_18736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=30192498494 ops=24524110 p=12 *)
Lemma bsim_18736_00 : ~ halts (TM_from_str "1RB1RG_0LC0RE_---1LD_1LE1LC_1RF1LG_1RA1RE_0RG0LE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 24524126). vm_cast_no_check (eq_refl (Some false)). Qed.
