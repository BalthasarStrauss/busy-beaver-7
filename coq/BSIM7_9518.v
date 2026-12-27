(* BSIM7_9518.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9518) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137893532797429 ops=42622086 p=12 *)
Lemma bsim_9518_00 : halts (TM_from_str "1RB1LC_1LA1RE_0LD1LF_1LE0LB_1RB0RB_0LG1LA_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42622102). vm_cast_no_check (eq_refl (Some true)). Qed.
