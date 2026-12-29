(* BSIM7_1002.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1002) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75286943287 ops=2004935 p=12 *)
Lemma bsim_1002_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_0LE0LF_1LA0LG_0LA---_0LB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2004951). vm_cast_no_check (eq_refl (Some true)). Qed.
