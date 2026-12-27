(* BSIM7_2163.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38310938428398 ops=30609548 p=12 *)
Lemma bsim_2163_00 : halts (TM_from_str "1RB0LD_1RC0LF_1LD0RA_0RG1LE_0LA1RA_---1LB_1RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30609564). vm_cast_no_check (eq_refl (Some true)). Qed.
