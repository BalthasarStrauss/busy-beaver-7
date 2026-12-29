(* BSIM7_14229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29196685653 ops=21131230 p=12 *)
Lemma bsim_14229_00 : halts (TM_from_str "1RB0RG_0RC1RD_1LD0LF_0LE1RE_1LC1LB_1RA1LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21131246). vm_cast_no_check (eq_refl (Some true)). Qed.
