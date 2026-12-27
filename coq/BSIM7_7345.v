(* BSIM7_7345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57784624090504 ops=20961376 p=10 *)
Lemma bsim_7345_00 : halts (TM_from_str "1RB0RA_1RC0RE_1LD1RA_0LB1LE_1LF0LD_1RC0LG_---0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20961392). vm_cast_no_check (eq_refl (Some true)). Qed.
