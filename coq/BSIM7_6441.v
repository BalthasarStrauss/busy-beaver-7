(* BSIM7_6441.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6441) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42364030113207 ops=28290900 p=12 *)
Lemma bsim_6441_00 : halts (TM_from_str "1RB0LB_0LC0LF_0RD1LD_1LE0RF_1LA---_1RG1LG_0RG1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28290916). vm_cast_no_check (eq_refl (Some true)). Qed.
