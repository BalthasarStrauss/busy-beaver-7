(* BSIM7_9666.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9666) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35645789591 ops=30941982 p=8 *)
Lemma bsim_9666_00 : halts (TM_from_str "1RB0RF_1RC0RG_1LD0LE_1RD0LC_1RE0LA_0RB1LC_1RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30941998). vm_cast_no_check (eq_refl (Some true)). Qed.
