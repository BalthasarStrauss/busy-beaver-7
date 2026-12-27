(* BSIM7_4085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52018559681325 ops=30284885 p=12 *)
Lemma bsim_4085_00 : halts (TM_from_str "1RB1LF_0LC1RC_0RE1RD_1LE---_1RG1RA_1RE0LF_0LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30284901). vm_cast_no_check (eq_refl (Some true)). Qed.
