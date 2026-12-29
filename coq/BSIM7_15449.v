(* BSIM7_15449.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15449) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28215922182317 ops=26565721 p=12 *)
Lemma bsim_15449_00 : halts (TM_from_str "1RB0RG_1LC1RG_0RD1LB_1LE1RE_1RF0RD_0RA1RD_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26565737). vm_cast_no_check (eq_refl (Some true)). Qed.
