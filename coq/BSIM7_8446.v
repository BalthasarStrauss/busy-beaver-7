(* BSIM7_8446.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8446) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41596859049661 ops=39825223 p=4 *)
Lemma bsim_8446_00 : halts (TM_from_str "1RB1RC_1LC1RA_0LE0LD_1LB0RE_1RF0LF_1LG0RA_---1RD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 39825239). vm_cast_no_check (eq_refl (Some true)). Qed.
