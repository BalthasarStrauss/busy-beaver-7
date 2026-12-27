(* BSIM7_9972.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=883482540411 ops=43601377 p=6 *)
Lemma bsim_9972_00 : halts (TM_from_str "1RB1RG_1RC0LA_1LD0RD_1RF0LE_1LD1LC_0RB1RA_0LC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43601393). vm_cast_no_check (eq_refl (Some true)). Qed.
