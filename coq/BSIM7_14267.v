(* BSIM7_14267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58958229441351 ops=24506563 p=12 *)
Lemma bsim_14267_00 : halts (TM_from_str "1RB1RA_0LC1RF_0LF1LD_0LE1LB_0RB0LG_1LA0RA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24506579). vm_cast_no_check (eq_refl (Some true)). Qed.
