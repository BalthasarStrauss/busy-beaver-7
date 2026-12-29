(* BSIM7_12231.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112932054669 ops=39448020 p=12 *)
Lemma bsim_12231_00 : halts (TM_from_str "1RB1LG_1LC0RF_0LF1LD_0LE1LB_1RA0RD_1LA1RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39448036). vm_cast_no_check (eq_refl (Some true)). Qed.
