(* BSIM7_1239.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=511446919177 ops=22176612 p=7 *)
Lemma bsim_1239_00 : halts (TM_from_str "1RB1LD_0RC0RB_0LD1RA_1LE0LB_0LF0LA_1RD0LG_---0LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22176628). vm_cast_no_check (eq_refl (Some true)). Qed.
