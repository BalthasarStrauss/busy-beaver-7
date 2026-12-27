(* BSIM7_5847.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5847) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57945950444046 ops=36119195 p=7 *)
Lemma bsim_5847_00 : halts (TM_from_str "1RB0RG_1LC1RA_1LF0RD_---0RE_0LB0RF_1RA0LF_1RC0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 36119211). vm_cast_no_check (eq_refl (Some true)). Qed.
