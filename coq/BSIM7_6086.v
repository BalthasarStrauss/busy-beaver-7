(* BSIM7_6086.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6086) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30913220792552 ops=21349851 p=12 *)
Lemma bsim_6086_00 : halts (TM_from_str "1RB1RG_1RC1LF_1RD1RA_1LE1RA_---0LB_0LE1LB_0RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21349867). vm_cast_no_check (eq_refl (Some true)). Qed.
