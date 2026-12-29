(* BSIM7_7306.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7306) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6090069519299710 ops=277260745 p=12 *)
Lemma bsim_7306_00 : halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LC0RF_1RD1LA_1RE1RA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 277260761). vm_cast_no_check (eq_refl (Some true)). Qed.
