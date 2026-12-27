(* BSIM7_2644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=191559329790664 ops=34643238 p=12 *)
Lemma bsim_2644_00 : halts (TM_from_str "1RB1LF_0LC1RG_0RE1LD_0LB0LA_1RF1RG_1RG---_1LC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34643254). vm_cast_no_check (eq_refl (Some true)). Qed.
