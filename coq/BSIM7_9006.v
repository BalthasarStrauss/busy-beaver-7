(* BSIM7_9006.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9006) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52396291076229 ops=41348102 p=8 *)
Lemma bsim_9006_00 : halts (TM_from_str "1RB1LF_1LC0RD_---1LA_1RE1LA_1LA1RG_0LA1LF_1RC0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41348118). vm_cast_no_check (eq_refl (Some true)). Qed.
