(* BSIM7_5739.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5739) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54452984155075 ops=22439821 p=10 *)
Lemma bsim_5739_00 : halts (TM_from_str "1RB1LE_0RC0RA_0LC0RD_1RE---_1LF0RE_0LG0LE_0RA0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22439837). vm_cast_no_check (eq_refl (Some true)). Qed.
