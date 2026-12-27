(* BSIM7_11430.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149350145017 ops=47337101 p=12 *)
Lemma bsim_11430_00 : halts (TM_from_str "1RB1LF_1RC0RA_0LD1RB_0LA1LE_---1LD_0LG0LB_0RA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47337117). vm_cast_no_check (eq_refl (Some true)). Qed.
