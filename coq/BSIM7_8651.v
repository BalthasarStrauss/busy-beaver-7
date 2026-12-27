(* BSIM7_8651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=180192960521 ops=39096477 p=12 *)
Lemma bsim_8651_00 : halts (TM_from_str "1RB0RB_1RC1LB_1RD1RA_0LE0LA_1LG0LF_1RC1LE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39096493). vm_cast_no_check (eq_refl (Some true)). Qed.
