(* BSIM7_15217.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15217) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42366988295 ops=22518582 p=12 *)
Lemma bsim_15217_00 : halts (TM_from_str "1RB1LF_0RC1LG_1RD0RA_1LE0LC_1LB1LD_0LA0LE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22518598). vm_cast_no_check (eq_refl (Some true)). Qed.
