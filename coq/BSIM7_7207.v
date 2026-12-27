(* BSIM7_7207.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61914283308 ops=36422987 p=8 *)
Lemma bsim_7207_00 : halts (TM_from_str "1RB0RB_1RC1LF_1LD0RA_1LE0LD_1LB1LC_1RA0LG_0RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36423003). vm_cast_no_check (eq_refl (Some true)). Qed.
