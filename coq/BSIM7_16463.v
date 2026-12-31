(* BSIM7_16463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26005059190834 ops=21014436 p=10 *)
Lemma bsim_16463_00 : halts (TM_from_str "1RB1LC_1RC1RF_1RD0LC_1LE0RA_0LA1LC_---0RG_1LD0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21014452). vm_cast_no_check (eq_refl (Some true)). Qed.
