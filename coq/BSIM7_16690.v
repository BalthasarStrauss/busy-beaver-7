(* BSIM7_16690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11674946554308 ops=22589975 p=12 *)
Lemma bsim_16690_00 : halts (TM_from_str "1RB---_1RC0RF_1RD0LG_1RE0LF_1RF0RA_1LD0LF_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22589991). vm_cast_no_check (eq_refl (Some true)). Qed.
