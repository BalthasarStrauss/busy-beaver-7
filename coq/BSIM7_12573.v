(* BSIM7_12573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42968655929757 ops=40496489 p=8 *)
Lemma bsim_12573_00 : halts (TM_from_str "1RB1LC_1LC1RF_1RE1LD_0LC1RA_1LE0RA_0RG0RB_---1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.
