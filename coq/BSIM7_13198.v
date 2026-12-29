(* BSIM7_13198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63724598305299 ops=30796331 p=12 *)
Lemma bsim_13198_00 : halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RE0LA_0RF0RE_1LB0RG_0LG1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30796347). vm_cast_no_check (eq_refl (Some true)). Qed.
