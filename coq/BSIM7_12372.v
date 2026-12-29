(* BSIM7_12372.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12372) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91712294161 ops=35245506 p=8 *)
Lemma bsim_12372_00 : halts (TM_from_str "1RB1LA_1LC1RC_0RA0LD_1LE1LC_1RF1RG_0RB0RE_---0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35245522). vm_cast_no_check (eq_refl (Some true)). Qed.
