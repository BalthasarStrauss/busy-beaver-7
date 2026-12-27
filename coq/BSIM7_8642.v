(* BSIM7_8642.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8642) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134934543177769 ops=37235637 p=12 *)
Lemma bsim_8642_00 : halts (TM_from_str "1RB1RE_0LC1LD_0RG1LD_1RA1LF_1RA0RA_1LC1LB_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37235653). vm_cast_no_check (eq_refl (Some true)). Qed.
