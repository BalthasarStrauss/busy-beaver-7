(* BSIM7_3304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=11917972845 ops=28872014 p=9 *)
Lemma bsim_3304_00 : ~ halts (TM_from_str "1RB1LB_1RC0LC_1LD1RE_1LB0LD_0RA1RF_0RG---_0LF1RD") c0.
Proof. apply (accel_nonhalts _ 9 (N.to_nat 200000) 28872030). vm_cast_no_check (eq_refl (Some false)). Qed.
