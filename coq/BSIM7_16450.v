(* BSIM7_16450.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16450) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84749403458 ops=20107489 p=8 *)
Lemma bsim_16450_00 : halts (TM_from_str "1RB0LF_1LC0RB_0LD0RD_0RA1LE_1LF0LG_1LA1RF_1LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20107505). vm_cast_no_check (eq_refl (Some true)). Qed.
