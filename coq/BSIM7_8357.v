(* BSIM7_8357.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=180181373493 ops=39234457 p=12 *)
Lemma bsim_8357_00 : halts (TM_from_str "1RB0RB_1RC1LB_1RD1RA_0LE0LA_1LG0LF_1LC1LE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39234473). vm_cast_no_check (eq_refl (Some true)). Qed.
