(* BSIM7_1177.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1177) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11422167493033 ops=21631674 p=8 *)
Lemma bsim_1177_00 : halts (TM_from_str "1RB1LF_0LC0LD_---0RD_1RE1RA_1LA1RG_0LA0RB_0RB0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21631690). vm_cast_no_check (eq_refl (Some true)). Qed.
