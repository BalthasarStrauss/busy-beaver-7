(* BSIM7_11139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63737783058 ops=39390430 p=12 *)
Lemma bsim_11139_00 : halts (TM_from_str "1RB0LG_1RC0RC_1RD1LA_1LE1LF_---1LD_0LA0RG_1LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39390446). vm_cast_no_check (eq_refl (Some true)). Qed.
