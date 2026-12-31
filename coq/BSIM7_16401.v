(* BSIM7_16401.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47450535987015 ops=21639543 p=12 *)
Lemma bsim_16401_00 : halts (TM_from_str "1RB1RA_1RC0LB_1LD1RE_---1LB_0RF1RE_1RG1LF_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21639559). vm_cast_no_check (eq_refl (Some true)). Qed.
