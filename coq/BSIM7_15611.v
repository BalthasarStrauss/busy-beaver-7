(* BSIM7_15611.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101321618747093 ops=26803987 p=12 *)
Lemma bsim_15611_00 : halts (TM_from_str "1RB0LC_1RC0LD_1LD1RF_1RA0LE_1LD0LE_0RD1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26804003). vm_cast_no_check (eq_refl (Some true)). Qed.
