(* BSIM7_9429.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47717264086851 ops=42382843 p=12 *)
Lemma bsim_9429_00 : halts (TM_from_str "1RB1LB_0LC0LF_0LA1RD_1RE0LA_0RF0RG_1LC1RE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42382859). vm_cast_no_check (eq_refl (Some true)). Qed.
