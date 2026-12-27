(* BSIM7_8950.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8950) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139640358774729 ops=41189572 p=12 *)
Lemma bsim_8950_00 : halts (TM_from_str "1RB1RG_0RC1RE_1LD0RC_0LB---_0LF1RA_1RB1LF_1RC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41189588). vm_cast_no_check (eq_refl (Some true)). Qed.
