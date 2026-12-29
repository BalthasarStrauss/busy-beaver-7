(* BSIM7_13860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32037336809490 ops=22817447 p=12 *)
Lemma bsim_13860_00 : halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0RE0LD_0LF0LB_0LG0RF_0RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22817463). vm_cast_no_check (eq_refl (Some true)). Qed.
