(* BSIM7_6873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75848550894 ops=30036508 p=12 *)
Lemma bsim_6873_00 : halts (TM_from_str "1RB1RE_1LC1RA_0LF0LD_1LE---_0RA1LF_1LE0LG_1LA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30036524). vm_cast_no_check (eq_refl (Some true)). Qed.
