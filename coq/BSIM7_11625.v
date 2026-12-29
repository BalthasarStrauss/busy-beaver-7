(* BSIM7_11625.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52396291076232 ops=41348102 p=8 *)
Lemma bsim_11625_00 : halts (TM_from_str "1RB1LF_1LC0RC_1RE1LD_1RB---_1LA1RG_0LA1LF_1RA0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41348118). vm_cast_no_check (eq_refl (Some true)). Qed.
