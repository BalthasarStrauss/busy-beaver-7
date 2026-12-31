(* BSIM7_15877.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15877) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58816064022490 ops=23591542 p=12 *)
Lemma bsim_15877_00 : halts (TM_from_str "1RB0LF_1RC0RA_1RD0RG_0RE1RA_1LE1RF_1LA0LF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23591558). vm_cast_no_check (eq_refl (Some true)). Qed.
