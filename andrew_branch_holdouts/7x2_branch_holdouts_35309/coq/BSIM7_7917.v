(* BSIM7_7917.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18340963090 ops=930745310 p=6 *)
Lemma bsim_7917_00 : halts (TM_from_str "1RB0RA_1RC0RE_1RD1RG_1RE0LD_1LF1RA_---1LD_0RB0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 930745326). vm_cast_no_check (eq_refl (Some true)). Qed.
