(* BSIM7_1306.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1306) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1334354306487010 ops=342708792 p=12 *)
Lemma bsim_1306_00 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA0RG_1LA1LE_0RA1RB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 342708808). vm_cast_no_check (eq_refl (Some true)). Qed.
