(* BSIM7_11145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90131548394891 ops=40860096 p=10 *)
Lemma bsim_11145_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_1LE1LD_0LA1LE_1LG---_1RD0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40860112). vm_cast_no_check (eq_refl (Some true)). Qed.
