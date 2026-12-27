(* BSIM7_4056.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4056) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=70702813317 ops=25288798 p=10 *)
Lemma bsim_4056_00 : ~ halts (TM_from_str "1RB0RF_0LC0LD_1RD1LB_1LE0RA_1RF1LC_0RG1RA_---1RC") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 25288814). vm_cast_no_check (eq_refl (Some false)). Qed.
