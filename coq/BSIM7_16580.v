(* BSIM7_16580.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16580) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21076867361 ops=22311134 p=10 *)
Lemma bsim_16580_00 : halts (TM_from_str "1RB0LC_1RC0LD_0LB0RG_1RA1LE_1LF1LB_0LB---_1RA0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22311150). vm_cast_no_check (eq_refl (Some true)). Qed.
