(* BSIM7_13555.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122352024468272 ops=28753958 p=12 *)
Lemma bsim_13555_00 : halts (TM_from_str "1RB1RA_0LC0RA_---0RD_1LE1RG_0LF0LC_1LG0LB_1RD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28753974). vm_cast_no_check (eq_refl (Some true)). Qed.
