(* BSIM7_1960.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1960) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891261290901 ops=28290900 p=12 *)
Lemma bsim_1960_00 : halts (TM_from_str "1RB0LB_0LC0LF_0RD1LD_1LE0RG_1LA---_0RG1LF_1RG1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28290916). vm_cast_no_check (eq_refl (Some true)). Qed.
