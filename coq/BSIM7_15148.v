(* BSIM7_15148.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15148) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12810948950364 ops=24477150 p=8 *)
Lemma bsim_15148_00 : halts (TM_from_str "1RB1LF_1RC0RC_1RD0RE_1LE1RC_1LG1RA_0LE0LA_1LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24477166). vm_cast_no_check (eq_refl (Some true)). Qed.
