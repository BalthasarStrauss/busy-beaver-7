(* BSIM7_14748.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34524495073207 ops=20246842 p=12 *)
Lemma bsim_14748_00 : halts (TM_from_str "1RB0LF_1RC0RB_1LD0RB_1LE0LC_1LA1LF_0LB0RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20246858). vm_cast_no_check (eq_refl (Some true)). Qed.
