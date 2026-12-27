(* BSIM7_4881.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113227213900281 ops=22270348 p=10 *)
Lemma bsim_4881_00 : halts (TM_from_str "1RB0LC_1LA0RG_1RD0LA_0RD1RE_0LF---_1RG1LF_1RB0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22270364). vm_cast_no_check (eq_refl (Some true)). Qed.
