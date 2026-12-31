(* BSIM7_17552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92038766005792 ops=22733215 p=12 *)
Lemma bsim_17552_00 : halts (TM_from_str "1RB1LG_1LC1RF_0RB0LD_0LE0LF_1RC1LA_1RB1RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22733231). vm_cast_no_check (eq_refl (Some true)). Qed.
