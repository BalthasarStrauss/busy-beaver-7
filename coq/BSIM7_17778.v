(* BSIM7_17778.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17778) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12654554836913 ops=24884921 p=12 *)
Lemma bsim_17778_00 : halts (TM_from_str "1RB1LF_1RC0LG_0LD0RC_1RA0LE_0LA1LE_0LA0LB_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24884937). vm_cast_no_check (eq_refl (Some true)). Qed.
