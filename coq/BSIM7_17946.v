(* BSIM7_17946.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51955291294580 ops=22005473 p=10 *)
Lemma bsim_17946_00 : halts (TM_from_str "1RB1RC_1RC0RB_0RD1RA_1LE0LG_1LF0LA_---0LD_1LA1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22005489). vm_cast_no_check (eq_refl (Some true)). Qed.
