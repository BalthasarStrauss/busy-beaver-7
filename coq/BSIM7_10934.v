(* BSIM7_10934.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10934) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125731379215 ops=46163746 p=6 *)
Lemma bsim_10934_00 : halts (TM_from_str "1RB1RG_1LC0RE_0LF0LD_1LA0RC_0RB1RA_1LD---_1RC1LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 46163762). vm_cast_no_check (eq_refl (Some true)). Qed.
