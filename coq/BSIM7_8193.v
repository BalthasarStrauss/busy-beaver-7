(* BSIM7_8193.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8193) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68596337588 ops=38338486 p=12 *)
Lemma bsim_8193_00 : halts (TM_from_str "1RB0LB_1LA1LC_1RC1RD_0RG1LE_1LD0RF_1LB1RE_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38338502). vm_cast_no_check (eq_refl (Some true)). Qed.
