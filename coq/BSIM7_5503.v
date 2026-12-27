(* BSIM7_5503.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=191558994220092 ops=35246789 p=12 *)
Lemma bsim_5503_00 : halts (TM_from_str "1RB0LC_1RC0RF_0RD0LC_1LE1RD_1LA0RF_1RG1RB_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35246805). vm_cast_no_check (eq_refl (Some true)). Qed.
