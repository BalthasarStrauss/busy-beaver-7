(* BSIM7_2822.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2822) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1472131292 ops=24461740 p=12 *)
Lemma bsim_2822_00 : ~ halts (TM_from_str "1RB---_1RC0LC_1LD1RF_1RE0LD_0RB1RA_0RG1LC_0RB0RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 24461756). vm_cast_no_check (eq_refl (Some false)). Qed.
