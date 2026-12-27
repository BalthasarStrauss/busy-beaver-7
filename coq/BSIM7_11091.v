(* BSIM7_11091.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11091) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59160937357514 ops=31023506 p=10 *)
Lemma bsim_11091_00 : halts (TM_from_str "1RB0LG_1RC0LC_0RD0RC_1LE1LB_1RF---_0LG1LF_0LA1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31023522). vm_cast_no_check (eq_refl (Some true)). Qed.
