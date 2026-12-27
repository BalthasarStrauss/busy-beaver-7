(* BSIM7_7263.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7263) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54136958159 ops=26151919 p=12 *)
Lemma bsim_7263_00 : halts (TM_from_str "1RB1RC_1LA1RB_1LD1RD_0LE1LG_0RB1LF_---0LC_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.
