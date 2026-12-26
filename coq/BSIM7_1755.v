(* BSIM7_1755.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1755) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58859266793 ops=25878081 p=12 *)
Lemma bsim_1755_00 : halts (TM_from_str "1RB0RC_0RC0RA_1RD0LG_1RE0LG_0LF---_1LA1LG_1LF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25878097). vm_cast_no_check (eq_refl (Some true)). Qed.
