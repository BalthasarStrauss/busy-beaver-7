(* BSIM7_2531.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2531) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23423707018839 ops=21143327 p=10 *)
Lemma bsim_2531_00 : halts (TM_from_str "1RB---_1RC1LF_1RD0RD_0RE1RG_1LF1RA_0LB0LF_0RC0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21143343). vm_cast_no_check (eq_refl (Some true)). Qed.
