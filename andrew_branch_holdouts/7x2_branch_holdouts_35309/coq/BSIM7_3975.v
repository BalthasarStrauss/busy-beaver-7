(* BSIM7_3975.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3975) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=669282850 ops=36389409 p=6 *)
Lemma bsim_3975_00 : ~ halts (TM_from_str "1RB0RD_1RC1RG_1RD0LC_1LE1RF_---1LC_1RA0RF_0LB0LF") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 36389425). vm_cast_no_check (eq_refl (Some false)). Qed.
