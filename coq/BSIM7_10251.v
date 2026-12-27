(* BSIM7_10251.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10251) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208549777559357 ops=43889323 p=12 *)
Lemma bsim_10251_00 : halts (TM_from_str "1RB1LC_1LC0RE_1RD0LC_0LA0RA_1LF0RG_1LD---_1LD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43889339). vm_cast_no_check (eq_refl (Some true)). Qed.
