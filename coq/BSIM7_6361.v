(* BSIM7_6361.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6361) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89060803617430 ops=37119774 p=12 *)
Lemma bsim_6361_00 : halts (TM_from_str "1RB1RE_1RC1LE_0RD0RB_1LA1RA_0LB0LF_1LG0LA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37119790). vm_cast_no_check (eq_refl (Some true)). Qed.
