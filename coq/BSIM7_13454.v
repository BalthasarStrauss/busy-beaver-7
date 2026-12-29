(* BSIM7_13454.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30277516132284 ops=41810112 p=8 *)
Lemma bsim_13454_00 : halts (TM_from_str "1RB1RF_0LC1RF_1RD1LC_0RE1LE_1RA0LC_1RG0RB_---1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41810128). vm_cast_no_check (eq_refl (Some true)). Qed.
