(* BSIM7_8668.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=279955979203720 ops=40330897 p=12 *)
Lemma bsim_8668_00 : halts (TM_from_str "1RB---_1LC0LA_0RE1RD_0LC0RD_0RB1LF_0LG1LB_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40330913). vm_cast_no_check (eq_refl (Some true)). Qed.
