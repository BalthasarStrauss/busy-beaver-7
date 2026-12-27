(* BSIM7_2501.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27184179656435 ops=34408121 p=12 *)
Lemma bsim_2501_00 : halts (TM_from_str "1RB1RB_1LC1RB_---1LD_1LE0LG_0LF0LB_0RA0LD_1LF1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34408137). vm_cast_no_check (eq_refl (Some true)). Qed.
