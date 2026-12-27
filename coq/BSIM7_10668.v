(* BSIM7_10668.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138547329706340 ops=38011348 p=12 *)
Lemma bsim_10668_00 : halts (TM_from_str "1RB1LF_1RC1LB_1LD0RB_---1RE_0LA1LA_1LD0LG_1LB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38011364). vm_cast_no_check (eq_refl (Some true)). Qed.
