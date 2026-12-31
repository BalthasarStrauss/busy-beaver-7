(* BSIM7_18539.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25347236471 ops=22321770 p=10 *)
Lemma bsim_18539_00 : halts (TM_from_str "1RB1RC_0RC---_1LD0RE_0RC0LG_1LF1RA_1LC0RD_1LF0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22321786). vm_cast_no_check (eq_refl (Some true)). Qed.
