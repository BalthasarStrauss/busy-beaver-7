(* BSIM7_15285.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15285) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=439804694495130 ops=20239676 p=12 *)
Lemma bsim_15285_00 : halts (TM_from_str "1RB0RE_1LC1RG_0LA0LD_1RE0LF_1RA0LB_1LD0LB_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20239692). vm_cast_no_check (eq_refl (Some true)). Qed.
