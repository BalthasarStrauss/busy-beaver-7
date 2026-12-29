(* BSIM7_7462.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7462) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53977425205 ops=349831990 p=5 *)
Lemma bsim_7462_00 : halts (TM_from_str "1RB0RE_1LC0LC_0RA0LD_1LB1LF_1RG1LF_1RA---_0RC0LA") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 349832006). vm_cast_no_check (eq_refl (Some true)). Qed.
