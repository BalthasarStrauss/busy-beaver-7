(* BSIM7_9415.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9415) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45225485496837 ops=42283573 p=12 *)
Lemma bsim_9415_00 : halts (TM_from_str "1RB1RF_0LC0RE_1LD0LC_1RE1LE_1RC1LA_---0RG_0RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42283589). vm_cast_no_check (eq_refl (Some true)). Qed.
