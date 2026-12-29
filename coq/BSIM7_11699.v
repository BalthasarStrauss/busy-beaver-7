(* BSIM7_11699.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11699) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4414600795882 ops=22185729 p=12 *)
Lemma bsim_11699_00 : halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1RB0LE_1LC1LE_0RD1RB_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22185745). vm_cast_no_check (eq_refl (Some true)). Qed.
