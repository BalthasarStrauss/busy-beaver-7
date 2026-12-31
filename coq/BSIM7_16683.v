(* BSIM7_16683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92813005013060 ops=21908174 p=11 *)
Lemma bsim_16683_00 : halts (TM_from_str "1RB0LG_0LC0RA_1LD0RB_1RE1LF_---1RA_0LA1LB_1LC0LE") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 21908190). vm_cast_no_check (eq_refl (Some true)). Qed.
