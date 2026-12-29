(* BSIM7_709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19638939360 ops=26196026 p=10 *)
Lemma bsim_709_00 : halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26196042). vm_cast_no_check (eq_refl (Some true)). Qed.
