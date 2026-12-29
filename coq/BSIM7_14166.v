(* BSIM7_14166.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14166) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125828802539 ops=24155906 p=12 *)
Lemma bsim_14166_00 : halts (TM_from_str "1RB0RD_1RC1LE_0LD0RA_1RB1LB_0LB1LF_1LG---_0LA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24155922). vm_cast_no_check (eq_refl (Some true)). Qed.
