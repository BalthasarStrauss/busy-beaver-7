(* BSIM7_14925.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14925) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47135104687879 ops=20092561 p=12 *)
Lemma bsim_14925_00 : halts (TM_from_str "1RB0RD_1LC1LB_1RD0LC_1RE0LF_1LA1RA_1LG---_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20092577). vm_cast_no_check (eq_refl (Some true)). Qed.
