(* BSIM7_13798.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39255763082 ops=21991603 p=12 *)
Lemma bsim_13798_00 : halts (TM_from_str "1RB---_0RC1LF_1RD0RD_0RE1RG_1LA0LG_0LB1LB_1RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21991619). vm_cast_no_check (eq_refl (Some true)). Qed.
