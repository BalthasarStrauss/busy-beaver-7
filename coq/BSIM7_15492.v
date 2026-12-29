(* BSIM7_15492.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15492) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121938535060647 ops=25194630 p=10 *)
Lemma bsim_15492_00 : halts (TM_from_str "1RB0LG_0RC0LE_0RD1RF_1LD0LE_1RA0LE_---0RG_0LD0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25194646). vm_cast_no_check (eq_refl (Some true)). Qed.
