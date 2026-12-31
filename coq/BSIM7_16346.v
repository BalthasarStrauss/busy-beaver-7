(* BSIM7_16346.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16346) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44178974171 ops=21477379 p=12 *)
Lemma bsim_16346_00 : halts (TM_from_str "1RB1LF_1LC1RE_1RA1LD_0LC0LA_1RG0RC_0RG1RE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21477395). vm_cast_no_check (eq_refl (Some true)). Qed.
