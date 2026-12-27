(* BSIM7_2195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586295029318 ops=30943983 p=12 *)
Lemma bsim_2195_00 : halts (TM_from_str "1RB1LF_1LC1RB_1RB0RD_0RG1RE_1LF1RC_0LD0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30943999). vm_cast_no_check (eq_refl (Some true)). Qed.
