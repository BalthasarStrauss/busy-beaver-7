(* BSIM7_1751.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1751) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6091349496397 ops=25815526 p=12 *)
Lemma bsim_1751_00 : halts (TM_from_str "1RB---_0LC0RC_1LF0LD_1LE1LA_1LB0RG_1RE1LC_1RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25815542). vm_cast_no_check (eq_refl (Some true)). Qed.
