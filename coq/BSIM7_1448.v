(* BSIM7_1448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113205846806739 ops=23560531 p=12 *)
Lemma bsim_1448_00 : halts (TM_from_str "1RB0RD_1LC1RF_0LD0LC_0RE1RA_1LA1LB_1RE1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23560547). vm_cast_no_check (eq_refl (Some true)). Qed.
