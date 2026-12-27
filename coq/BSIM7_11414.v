(* BSIM7_11414.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150690505665801 ops=47302263 p=9 *)
Lemma bsim_11414_00 : halts (TM_from_str "1RB1LC_1LA1RD_1LB1LE_0RG1RB_1LF0LA_0RF1RC_---0LF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 47302279). vm_cast_no_check (eq_refl (Some true)). Qed.
