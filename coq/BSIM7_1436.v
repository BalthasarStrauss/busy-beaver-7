(* BSIM7_1436.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1436) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=178378860770 ops=23455331 p=12 *)
Lemma bsim_1436_00 : halts (TM_from_str "1RB0RG_0RC1LF_1RD1RE_0RE0RA_1LB0LF_1LC0LC_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23455347). vm_cast_no_check (eq_refl (Some true)). Qed.
