(* BSIM7_2959.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2959) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=632339358749 ops=24783217 p=9 *)
Lemma bsim_2959_00 : halts (TM_from_str "1RB1LB_1LC0RB_0LE0LD_1RA---_1LF0RE_0LG0LB_0RA1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24783233). vm_cast_no_check (eq_refl (Some true)). Qed.
