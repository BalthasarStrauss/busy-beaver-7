(* BSIM7_9164.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70231210077960 ops=32336937 p=12 *)
Lemma bsim_9164_00 : halts (TM_from_str "1RB0RF_0LC1RA_---0RD_1LE0LB_1LF1LG_1LA0LD_1RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32336953). vm_cast_no_check (eq_refl (Some true)). Qed.
